import Test262IteratorFlatDelegateCalls

/-! Each observation obtains one result and reads value and done
from that same object. No second request is made between the reads. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorFlatDelegate
open Objects
open GeneratorMeta (V guarded flag)
open IteratorTrace (Memory)
open IteratorMapped (Base Read prepare Prepared prepared)
open IteratorConsumer (beginHelper Began began resume Resumed resumed)
open IteratorPlan (staticRead static_get)
open IteratorResult (doneKey valueKey)
open IteratorCrossBrand (genFn)

structure Program where
  source : List Nat
  offsets : List Nat
  expected : List Nat
  activeDone : Bool
  lastValue : Values.Datum
  lastDone : Bool
  deriving Repr, Lean.ToExpr

structure Active where
  base : Base
  offsets : List Nat
  id : ObjectId

def enter (p : Program) : Option (Active × Memory) := do
  let (b,t) ← prepare IteratorMapped.initial (.plain p.source)
  let (i,u) ← beginHelper (context b p.offsets) .flatMap t b.source (.object genFn)
  return (⟨b,p.offsets,i⟩,u)

def Entered (p : Program) (a : Active) (h : Memory) :=
  ∃ t, Prepared IteratorMapped.initial (.plain p.source) a.base t ∧
    a.offsets = p.offsets ∧ Began (context a.base a.offsets) .flatMap t a.base.source (.object genFn) a.id h

theorem entered {p a h} (ok : enter p = some (a,h)) : Entered p a h := by
  unfold enter at ok
  obtain ⟨⟨b,t⟩,src,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨i,u⟩,ran,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨t,prepared src,rfl,began ran⟩

def one (a : Active) (h : Memory) (v : V) (doneFlag : Bool) : Option Memory := do
  let (.normal (.object j),t) ← resume (hooks a.base a.offsets) h a.id .next [] | none
  guard (decide (staticRead t j valueKey = some v))
  guard (decide (staticRead t j doneKey = some (flag doneFlag)))
  return t

def Checked (a : Active) (h : Memory) (v : V) (doneFlag : Bool) (t : Memory) :=
  ∃ j, Resumed (hooks a.base a.offsets) h a.id .next (.normal (.object j),t) ∧
    Read t j valueKey v ∧ Read t j doneKey (flag doneFlag)

theorem checked {a h v b t} (ok : one a h v b = some t) : Checked a h v b t := by
  unfold one at ok
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,value,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,done_,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨_,resumed ran,static_get (of_decide_eq_true (guarded value)),
      static_get (of_decide_eq_true (guarded done_))⟩
  · cases rest

end JsProof.Test262.IteratorFlatDelegate
