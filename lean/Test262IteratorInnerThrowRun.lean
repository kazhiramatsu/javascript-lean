import Test262IteratorInnerThrowCalls

/-! The first inspection follows creation of the suspended helper.
The second uses the state returned by resuming it. The actual thrown
object is checked against the named constructor by identity. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInnerThrow
open Objects
open GeneratorMeta (key guarded)
open IteratorTrace (Memory)
open IteratorClosure (inspect Inspected inspected)
open IteratorConsumer (beginHelper Began resume Resumed)
open IteratorPlan (staticRead static_get)
open IteratorInputs (callback)

def run (p : Program) : Option Memory := do
  let (l,h) ← setup p.field
  let c := context l p
  let (j,t) ← beginHelper c .flatMap h l.outer (.object callback)
  guard (inspect t l.outer (some p.before))
  let (.throwValue (.object error),u) ← resume c.hooks t j .next [] | none
  guard (p.custom && decide (staticRead u error (key "constructor") = some (.object l.error)))
  guard (inspect u l.outer (some p.after))
  return u

def Checked (p : Program) (u : Memory) :=
  ∃ l h j t error,
    let c := context l p
    Prepared p.field l h ∧ Began c .flatMap h l.outer (.object callback) j t ∧
    Inspected c.hooks.call t l.outer (some p.before) ∧
    Resumed c.hooks t j .next (.throwValue (.object error),u) ∧ p.custom = true ∧
    Get c.hooks.call u error (key "constructor") (.object error) u.nodes.length
      (.normal (.object l.error),u) ∧ Inspected c.hooks.call u l.outer (some p.after)

theorem checked {p u} (ok : run p = some u) : Checked p u := by
  unfold run at ok
  obtain ⟨⟨l,h⟩,created,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨j,t⟩,began,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨answer,ran,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,caught,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨which,ctor⟩ := Bool.and_eq_true_iff.mp (guarded caught)
    obtain ⟨_,after,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨l,h,j,t,_,prepared created,IteratorConsumer.began began,
      inspected (guarded before) _,IteratorConsumer.resumed ran,which,
      static_get (of_decide_eq_true ctor) _,inspected (guarded after) _⟩
  · cases rest

def check (p : Program) := (run p).isSome
def Verified (p : Program) := ∃ u, Checked p u

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases result : run p with
  | none => rw [result] at ok; cases ok
  | some u => exact ⟨u,checked result⟩

end JsProof.Test262.IteratorInnerThrow
