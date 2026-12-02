module

public import Lean.Data.Json
public import LeanAgent.Util
public import LeanAgent.Json
public import LeanAgent.ToolSpec
public import LeanAgent.ToolSet
public meta import LeanAgent.Json
public meta import LeanAgent.ToolSpec
public meta import LeanAgent.ToolSet

/-!
A value-level DSL for the common case: tools whose arguments are a fixed set of
non-blank string fields (query, path, content, code, …). The caller still owns
the closed `Tool` inductive — that is what carries the safety guarantee — but
`mkToolSet` generates the repetitive `decode`/`decodeTagged`/`encodeTagged`/
`name`/`argumentsJson`/`specs` plumbing uniformly and fail-closed, so a new tool
is a few lines instead of ~7 near-identical definitions.
-/

namespace LeanAgent

open Lean

public section

/-- One tool, described as an ordered list of required string fields plus the
maps to/from the caller's closed `Tool` type.

* `build vals` receives the field values in `fields` order and returns the tool
  (it only fails if the caller's own invariant beyond non-blankness fails; the
  DSL already guarantees each value is present and non-blank).
* `project t` returns the field values iff `t` is *this* constructor, else
  `none`; that is how encoding/naming dispatch back to the right declaration. -/
public structure ToolDecl (Tool : Type) where
  name : String
  description : String
  fields : List String
  build : List String → Except DecodeError Tool
  project : Tool → Option (List String)
  /-- This tool's effect on the store (read / propose / commit). Defaults to `read`. -/
  effect : ToolEffect := .read

/-- Property JSON for a string field. -/
@[expose] public def strProp (field : String) : String × Json :=
  (field, Json.mkObj [("type", Json.str "string")])

@[expose] public def ToolDecl.spec {Tool : Type} (d : ToolDecl Tool) : ToolSpec := {
  name := d.name
  description := d.description
  parameters := objectParams d.fields.toArray (d.fields.map strProp)
}

/-- Read each declared field as a non-blank string, in order, from `args`.
`ctx` is the error context (e.g. `tool.read_file`); `extra` names any keys that
are allowed in addition to the fields (used to allow the `tag` key when decoding
the tagged transcript form). -/
@[expose] public def readFields (ctx : String) (fields : List String) (extra : List String)
    (args : Json) : Except DecodeError (List String) := do
  let o ← asObj ctx args
  exactFields ctx (extra ++ fields) o
  fields.mapM fun f => do
    let v ← strField ctx f args
    if nonemptyText v then pure v
    else .error (.illFormed s!"{ctx}.{f}" "blank")

/-- Find the declaration matching a wire tool name. -/
@[expose] public def declByName {Tool : Type} (decls : List (ToolDecl Tool)) (name : String) :
    Option (ToolDecl Tool) :=
  decls.find? (·.name == name)

/-- Build a `ToolSet` from a closed list of `ToolDecl`s. Off-catalog names/tags
are rejected with `invalidTag`, unknown fields with `unknownFields`, and blank
values with `illFormed` — the same fail-closed behavior as a hand-written set.

`execute?` defaults to observation-only (`fun _ => none`); pass a real projection
for tools that can be replayed purely (like `echo`).

A constructor that no declaration projects is not caught here: `name` would be
empty and `effect` would be `.read`. Every catalog therefore `#guard`s
`ToolSet.covers` on `samples% Tool`, one value per constructor generated from the
inductive (`LeanAgent.Samples`), which turns a missing arm, a dead declaration
or a duplicate name into a build error. -/
@[expose] public def mkToolSet {Tool : Type} (decls : List (ToolDecl Tool))
    (execute? : Tool → Option String := fun _ => none)
    (isCite : Tool → Bool := fun _ => false)
    (usableCite : String → Bool := fun s => nonemptyText s) : ToolSet Tool :=
  -- The first declaration whose `project` matches, with its extracted values.
  -- Every reachable tool must be covered by some declaration.
  let matchDecl (t : Tool) : Option (ToolDecl Tool × List String) :=
    match decls.find? (fun d => (d.project t).isSome) with
    | some d => some (d, (d.project t).getD [])
    | none => none
  {
    specs := (decls.map ToolDecl.spec).toArray
    execute?, isCite, usableCite
    effect := fun t =>
      match matchDecl t with | some (d, _) => d.effect | none => .read
    name := fun t =>
      match matchDecl t with | some (d, _) => d.name | none => ""
    argumentsJson := fun t =>
      match matchDecl t with
      | some (d, vals) => Json.mkObj (List.zip d.fields (vals.map Json.str))
      | none => Json.mkObj []
    encodeTagged := fun t =>
      match matchDecl t with
      | some (d, vals) => Json.mkObj (("tag", Json.str d.name) :: List.zip d.fields (vals.map Json.str))
      | none => Json.mkObj [("tag", Json.str "")]
    decode := fun name args =>
      match declByName decls name with
      | none => .error (.invalidTag "tool" "name" name)
      | some d => do d.build (← readFields s!"tool.{d.name}" d.fields [] args)
    decodeTagged := fun j => do
      let tag ← strField "tool" "tag" j
      match declByName decls tag with
      | none => .error (.invalidTag "tool" "tag" tag)
      | some d => do d.build (← readFields "tool" d.fields ["tag"] j)
  }

/-! ## The quantified form, for every catalog `mkToolSet` builds -/

/-- `decode` succeeds only on a declared name: for every string, not one. -/
public theorem mkToolSet_decode_declared {Tool : Type} (decls : List (ToolDecl Tool))
    (execute? : Tool → Option String) (isCite : Tool → Bool) (usableCite : String → Bool)
    (name : String) (args : Json) (t : Tool)
    (h : (mkToolSet decls execute? isCite usableCite).decode name args = .ok t) :
    ∃ d ∈ decls, d.name = name := by
  simp only [mkToolSet] at h
  split at h
  · cases h
  · rename_i d hd
    exact ⟨d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩

/-- `decodeTagged` succeeds only on a declared tag. -/
public theorem mkToolSet_decodeTagged_declared {Tool : Type} (decls : List (ToolDecl Tool))
    (execute? : Tool → Option String) (isCite : Tool → Bool) (usableCite : String → Bool)
    (j : Json) (t : Tool)
    (h : (mkToolSet decls execute? isCite usableCite).decodeTagged j = .ok t) :
    ∃ tag, strField "tool" "tag" j = .ok tag ∧ ∃ d ∈ decls, d.name = tag := by
  simp only [mkToolSet, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i tag htag
    refine ⟨tag, htag, ?_⟩
    split at h
    · cases h
    · rename_i d hd
      exact ⟨d, List.mem_of_find?_eq_some hd, by simpa using List.find?_some hd⟩

/-- A name no declaration carries never decodes, whatever the arguments. -/
public theorem mkToolSet_decode_off_catalog {Tool : Type} (decls : List (ToolDecl Tool))
    (execute? : Tool → Option String) (isCite : Tool → Bool) (usableCite : String → Bool)
    (name : String) (hn : ∀ d ∈ decls, d.name ≠ name) (args : Json) :
    ∀ t, (mkToolSet decls execute? isCite usableCite).decode name args ≠ .ok t := by
  intro t h
  obtain ⟨d, hd, hname⟩ := mkToolSet_decode_declared decls execute? isCite usableCite name args t h
  exact hn d hd hname

/-! ## Convenience constructors for the most common shapes -/

/-- A tool with no arguments: its arguments are the empty object, and any key is
refused as unknown. `get t` is true iff `t` is this constructor. -/
@[expose] public def toolDecl0 {Tool : Type} (name description : String)
    (mk : Tool) (get : Tool → Bool) : ToolDecl Tool := {
  name, description, fields := []
  build := fun vals => match vals with
    | [] => .ok mk
    | _ => .error (.illFormed s!"tool.{name}" "arity")
  project := fun t => if get t then some [] else none
}

/-- A tool with a single required string field. -/
@[expose] public def toolDecl1 {Tool : Type} (name description field : String)
    (mk : String → Tool) (get : Tool → Option String) : ToolDecl Tool := {
  name, description, fields := [field]
  build := fun vals => match vals with
    | [v] => .ok (mk v)
    | _ => .error (.illFormed s!"tool.{name}" "arity")
  project := fun t => (get t).map (fun v => [v])
}

/-- A tool with two required string fields. -/
@[expose] public def toolDecl2 {Tool : Type} (name description f1 f2 : String)
    (mk : String → String → Tool) (get : Tool → Option (String × String)) : ToolDecl Tool := {
  name, description, fields := [f1, f2]
  build := fun vals => match vals with
    | [a, b] => .ok (mk a b)
    | _ => .error (.illFormed s!"tool.{name}" "arity")
  project := fun t => (get t).map (fun (a, b) => [a, b])
}

/-! ## Tests: a two-tool demo set exercising the generated machinery. -/

private inductive Demo where
  | one (q : String)
  | two (p c : String)
  deriving Repr, BEq

private def demoSet : ToolSet Demo := mkToolSet [
  toolDecl1 "search" "one field" "query" Demo.one
    (fun | .one q => some q | _ => none),
  toolDecl2 "put" "two fields" "path" "content" Demo.two
    (fun | .two p c => some (p, c) | _ => none)
]

#guard (demoSet.specs.map (·.name)).toList == ["search", "put"]

-- decode by name
#guard
  match demoSet.decode "search" (Json.mkObj [("query", Json.str "hi")]) with
  | .ok (.one "hi") => true
  | _ => false

-- off-catalog name refuses
#guard
  match demoSet.decode "shell" (Json.mkObj [("cmd", Json.str "rm")]) with
  | .error (.invalidTag "tool" "name" "shell") => true
  | _ => false

-- unknown field fails closed
#guard
  match demoSet.decode "search" (Json.mkObj [("query", Json.str "hi"), ("x", Json.str "y")]) with
  | .error (.unknownFields "tool.search" ["x"]) => true
  | _ => false

-- blank value rejected
#guard
  match demoSet.decode "search" (Json.mkObj [("query", Json.str "  ")]) with
  | .error (.illFormed "tool.search.query" "blank") => true
  | _ => false

-- two-field decode + argumentsJson + tagged round-trip
#guard
  match demoSet.decode "put" (Json.mkObj [("path", Json.str "a"), ("content", Json.str "b")]) with
  | .ok t =>
    demoSet.name t == "put" &&
      Json.compress (demoSet.argumentsJson t) == "{\"content\":\"b\",\"path\":\"a\"}" &&
      (match demoSet.decodeTagged (demoSet.encodeTagged t) with
       | .ok t2 => t2 == t
       | .error _ => false)
  | _ => false

-- the catalog covers the inductive, and a missing arm is caught
#guard demoSet.covers [.one "q", .two "p" "c"]
#guard !demoSet.covers [.one "q"]
private def demoSetMissingTwo : ToolSet Demo := mkToolSet [
  toolDecl1 "search" "one field" "query" Demo.one
    (fun | .one q => some q | _ => none)
]
#guard !demoSetMissingTwo.covers [.one "q", .two "p" "c"]
private def demoSetDuplicate : ToolSet Demo := mkToolSet [
  toolDecl1 "search" "one field" "query" Demo.one
    (fun | .one q => some q | _ => none),
  toolDecl2 "search" "two fields" "path" "content" Demo.two
    (fun | .two p c => some (p, c) | _ => none)
]
#guard !demoSetDuplicate.covers [.one "q", .two "p" "c"]

-- a tool with no arguments: `{}` decodes, any key is unknown, and it is covered
private inductive Demo0 where
  | ping
  | say (text : String)
  deriving Repr, BEq

private def demo0Set : ToolSet Demo0 := mkToolSet [
  toolDecl0 "ping" "no fields" Demo0.ping (fun | .ping => true | _ => false),
  toolDecl1 "say" "one field" "text" Demo0.say (fun | .say s => some s | _ => none)
]

#guard
  match demo0Set.decode "ping" (Json.mkObj []) with
  | .ok .ping => true
  | _ => false
#guard
  match demo0Set.decode "ping" (Json.mkObj [("x", Json.str "y")]) with
  | .error (.unknownFields "tool.ping" ["x"]) => true
  | _ => false
#guard Json.compress (demo0Set.argumentsJson .ping) == "{}"
#guard demo0Set.covers [.ping, .say "s"]

-- tagged decode rejects an off-catalog tag
#guard
  match demoSet.decodeTagged (Json.mkObj [("tag", Json.str "nope"), ("query", Json.str "x")]) with
  | .error (.invalidTag "tool" "tag" "nope") => true
  | _ => false

end

end LeanAgent
