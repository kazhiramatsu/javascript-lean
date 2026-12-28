import Test262LiteralKeysProperty

/-!
A suspended key retains its home, pending definition and suffix. Resumption supplies the computed key even when an outer variable called yield exists. A throw aborts the suffix without publishing the unfinished object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralKeys
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open LiteralMethod (Closure Registry fresh retrieve)
open GeneratorMeta (unpack repack)
open LiteralMethod (Probe)
open Classes.WithComputed (Prim keyOf)
structure Pause where
  home : ObjectId
  pending : Option Entry
  rest : List Instr

inductive Stop where
  | paused (v : V) (next : Pause)
  | completed (v : V)
  | raised (v : V)

def publish (h : Store) (home : ObjectId) : Store :=
  log {h with extra := {h.extra with visible := .object home}} (.published home)

def finish (h : Store) (home : ObjectId) (returns : Bool) : Stop × Store :=
  let v := if returns then Objects.Value.object home else .undef
  (.completed v,log h (.completed v))

def suspend (h : Store) (home : ObjectId) (x : Prim) (p : Option Entry) (xs : List Instr) :
    Stop × Store := (.paused (.primitive x.datum) ⟨home,p,xs⟩,log h (.yieldPoint (.primitive x.datum)))

def scan (strict : Bool) (h : Store) (home : ObjectId) : List Instr → Option (Stop × Store)
  | [] => none
  | .put s b::rest => do
    let (r,t) ← property strict h home s b
    match r with
    | .normal () => scan strict t home rest
    | .throwValue v => pure (.raised v,t)
    | .typeError => none
  | .pause x p::rest => some (suspend h home x p rest)
  | .publish::rest => scan strict (publish h home) home rest
  | [.finish ret] => some (finish h home ret)
  | .finish _::_ => none

inductive Scans (strict : Bool) (home : ObjectId) : Store → List Instr → Stop × Store → Prop
  | put {h s b rest t out} (prop : property strict h home s b = some (.normal (),t))
      (tail : Scans strict home t rest out) : Scans strict home h (.put s b::rest) out
  | abrupt {h s b rest e t} (prop : property strict h home s b = some (.throwValue e,t)) :
      Scans strict home h (.put s b::rest) (.raised e,t)
  | paused {h x p rest} : Scans strict home h (.pause x p::rest) (suspend h home x p rest)
  | published {h rest out} (tail : Scans strict home (publish h home) rest out) :
      Scans strict home h (.publish::rest) out
  | completed {h ret} : Scans strict home h [.finish ret] (finish h home ret)

theorem scan_iff {strict h home xs out} :
    scan strict h home xs = some out ↔ Scans strict home h xs out := by
  constructor
  · induction xs generalizing h with
    | nil => intro ok; cases ok
    | cons x xs ih =>
      cases x with
      | put s b =>
        intro ok
        obtain ⟨⟨r,t⟩,prop,ok⟩ := unpack ok
        cases r with
        | normal u => exact .put prop (ih ok)
        | throwValue e => cases ok; exact .abrupt prop
        | typeError => cases ok
      | pause => intro ok; cases ok; exact .paused
      | publish => exact fun ok => .published (ih ok)
      | finish => cases xs <;> intro ok <;> cases ok; exact .completed
  · intro deriv
    induction deriv with
    | put prop _ ih => exact repack prop ih
    | abrupt prop => exact repack prop rfl
    | paused | completed => rfl
    | published _ ih => exact ih

theorem throw_stops (strict : Bool) (h : Store) (home : ObjectId) (b : Entry) (xs : List Instr) :
    let (id,t) := failure h
    Scans strict home h (.put .raise b::xs) (.raised (.object id),t) ∧
      t.extra.methods = h.extra.methods ∧ t.extra.visible = h.extra.visible :=
  ⟨.abrupt (raised h strict home b).1,rfl,rfl⟩

theorem key_pending (strict : Bool) (h : Store) (home : ObjectId) (v : Prim) (b : Entry)
    (rest : List Instr) :
    ∃ t, Scans strict home h (.pause v (some b)::rest)
      (.paused (.primitive v.datum) ⟨home,some b,rest⟩,t) ∧
      t.extra.visible = h.extra.visible ∧ t.extra.methods = h.extra.methods ∧ t.nodes = h.nodes :=
  ⟨_,.paused,rfl,rfl,rfl⟩

def start (strict : Bool) (h : Store) (xs : List Instr) : Option (Stop × Store) :=
  let (home,t) := h.allocate fresh
  scan strict t home xs

def resume (strict : Bool) (h : Store) (p : Pause) (x : Prim) : Option (Stop × Store) :=
  let t := log h (.received (.primitive x.datum))
  match p.pending with
  | some b => scan strict t p.home (.put (.primitive x) b::p.rest)
  | none => scan strict t p.home p.rest

theorem resumed_key (strict : Bool) (h : Store) (home : ObjectId) (b : Entry)
    (rest : List Instr) (x : Prim) (out) :
    resume strict h ⟨home,some b,rest⟩ x = some out ↔
    Scans strict home (log h (.received (.primitive x.datum))) (.put (.primitive x) b::rest) out :=
  scan_iff

theorem resumed_effect {strict h home b rest x out} (step :
    resume strict h ⟨home,some b,rest⟩ x = some out) :
    ∃ name t, nameOf x = some name ∧
      define strict (log h (.received (.primitive x.datum))) home name b = some t ∧
      Scans strict home t rest out := by
  obtain ⟨⟨r,t⟩,prop,restOk⟩ := unpack step
  cases r with
  | normal u =>
    obtain ⟨name,u,ok,done⟩ := property_iff.mp prop
    obtain ⟨_,named,last⟩ := unpack ok
    cases last
    exact ⟨_,_,named,done,scan_iff.mp restOk⟩
  | typeError => cases restOk
  | throwValue =>
    obtain ⟨⟨r,u⟩,ev,done⟩ := unpack prop
    obtain ⟨_,_,endOk⟩ := unpack ev
    cases endOk
    obtain ⟨_,_,eq⟩ := unpack done
    cases eq

end JsProof.Test262.LiteralKeys
