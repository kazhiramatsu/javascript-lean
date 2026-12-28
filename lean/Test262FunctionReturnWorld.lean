import Test262FunctionReturnFrame

/-!
Closure identities remain available after an enclosing call returns. Most code paths use the generic base constructor and TryFlow return discharge. A failure to find a supported operation is distinct from a modeled JavaScript exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)

open TryFlow (Action)
open FunctionNew

abbrev Registry := List (ObjectId × Closure)

structure State where
  functions : Registry := []
  globals : Object := {}
  evalCount : Nat := 0
  builds : Nat := 0

abbrev World := Heap State

def reject : Calls State := fun _ _ _ h => (.typeError,h)
def setup (name : String) (arity : Nat) (s : State := {}) : World :=
  (ordinary (base s) name arity).2

def initial (h : World) := (h.allocate {prototype := some 4}).2

def readAt (h : World) (i : ObjectId) (name : String) : Option V := do
  let (.normal v,_) ← Objects.get reject h i (key name) (.object i) 4 | none
  pure v

def putAt (h : World) (i : ObjectId) (name : String) (x : V) : Option World := do
  let (.normal true,t) ← Objects.set reject h i (key name) x (.object i) 4 | none
  pure t

theorem readAt_iff {h i name v} :
    readAt h i name = some v ↔ ∃ t, Get reject h i (key name) (.object i) 4 (.normal v,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,_⟩,got,ok⟩ := unpack ok
    cases c <;> cases ok
    exact ⟨_,Objects.get_iff.mpr got⟩
  · rintro ⟨t,got⟩
    exact repack (Objects.get_iff.mp got) rfl

theorem putAt_iff {h i name x t} :
    putAt h i name x = some t ↔ Set reject h i (key name) x (.object i) 4 (.normal true,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,_⟩,wrote,ok⟩ := unpack ok
    cases c with
    | normal flag => cases flag <;> cases ok; exact Objects.set_iff.mpr wrote
    | _ => cases ok
  · intro wrote
    exact repack (Objects.set_iff.mp wrote) rfl

def write (i : ObjectId) (name : String) (x : V) : Action World V := fun h => do
  pure (.normal (some x),← putAt h i name x)

def declare (h : World) (name : String) (c : Closure) : ObjectId × World :=
  let (i,t) := ordinary h name c.code.names.length
  (i,{t with extra := {t.extra with functions := (i,c)::t.extra.functions}})

def bodyAt (i : ObjectId) : Registry → Option Closure
  | [] => none
  | (j,c)::rest => if i = j then some c else bodyAt i rest

def invoke (h : World) (i : ObjectId) (xs : List V) : Option V := do
  let c ← bodyAt i h.extra.functions
  let (v,_) ← c.run xs
  pure v

theorem fresh_body (h name c) :
    let (i,t) := declare h name c
    bodyAt i t.extra.functions = some c ∧ t.extra.globals = h.extra.globals := by
  dsimp only [declare,bodyAt]
  rw [ite_eq_left rfl]
  exact ⟨rfl,rfl⟩

theorem existing_body (h name c) (i : ObjectId)
    (earlier : i ≠ (declare h name c).1) :
    bodyAt i (declare h name c).2.extra.functions = bodyAt i h.extra.functions := by
  dsimp only [declare,bodyAt] at *
  rw [ite_eq_right earlier]
  rfl

theorem direct {h i c xs v f}
    (stored : bodyAt i h.extra.functions = some c) (ran : c.run xs = some (v,f)) :
    invoke h i xs = some v :=
  repack stored (repack ran rfl)

def create (h : World) (body : Base.Body State) :=
  Base.construct reject body 0 5 1 h

theorem enters (name arity s) (body : Base.Body State)
    {out} (ok : body 6 (initial (setup name arity s)) = some out) :
    Base.Constructed reject body 0 5 1 (setup name arity s) (out.map (Base.result 6)) :=
  Base.Constructed.entered (value := .object 4) (t := setup name arity s)
    (Objects.get_iff.mpr rfl) rfl ok

theorem finish {name arity s} {body : ObjectId → Action World V} {result h}
    (ok : ReturnFlow.Invocation .undef (body 6) (initial (setup name arity s)) (.ok result) h) :
    create (setup name arity s) (Base.returned body) = some (.normal (Base.result 6 result),h) :=
  Base.construct_iff.mpr (enters name arity s (Base.returned body) (out := (.normal result,h))
    (Base.returned_iff.mpr ⟨_,ok,rfl⟩))

theorem early {name arity s} {first later : ObjectId → Action World V} {v h}
    (ok : first 6 (initial (setup name arity s)) = some (.returned v,h)) :
    create (setup name arity s) (Base.returned (fun i => BlockAbrupt.follow (first i) (later i))) =
      some (.normal (Base.result 6 v),h) :=
  finish (ReturnFlow.preempts ok (later 6) .undef)

end JsProof.Test262.FunctionReturn
