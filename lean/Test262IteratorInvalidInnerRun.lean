import Test262IteratorInvalidInnerCalls

/-! A fresh outer instance starts each body. Both closed field
observations use the heap at the corresponding point in time. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorInvalidInner
open Objects
open GeneratorMeta (V guarded)
open IteratorTrace (Memory)
open IteratorClosure (inspect Inspected inspected)
open IteratorConsumer (beginHelper Began resume Resumed)
open IteratorInputs (callback)

def runOne (s : Spec) (cls : ObjectId) (h : Memory) (v : V) : Option Memory := do
  let (i,t) ← IteratorLazy.create h cls (some s.field)
  let c := context ⟨s,i,v⟩
  let (id,u) ← beginHelper c .flatMap t i (.object callback)
  guard (inspect u i (some s.before))
  let (.typeError,z) ← resume c.hooks u id .next [] | none
  guard (s.typeError && inspect z i (some s.after))
  return z

def Checked (s : Spec) (cls : ObjectId) (h : Memory) (v : V) (z : Memory) :=
  ∃ i t id u,
    let c := context ⟨s,i,v⟩
    IteratorLazy.Created h cls (some s.field) i t ∧ Began c .flatMap t i (.object callback) id u ∧
    Inspected c.hooks.call u i (some s.before) ∧
    Resumed c.hooks u id .next (.typeError,z) ∧ s.typeError = true ∧
    Inspected c.hooks.call z i (some s.after)

theorem checked {s cls h v z} (ok : runOne s cls h v = some z) : Checked s cls h v z := by
  unfold runOne at ok
  obtain ⟨⟨i,t⟩,fresh,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨id,u⟩,started,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,before,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next eq =>
    cases eq
    obtain ⟨_,observed,last⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨kind,after⟩ := Bool.and_eq_true_iff.mp (guarded observed)
    cases last
    exact ⟨i,t,id,u,IteratorLazy.created fresh,IteratorConsumer.began started,
      inspected (guarded before) _,IteratorConsumer.resumed ran,kind,inspected after _⟩
  · cases rest

theorem fresh_outer {s cls h v z} (ok : Checked s cls h v z) :
    ∃ i t u, h.node i = none ∧ IteratorClosure.initializeField t i (some s.field) = some u := by
  obtain ⟨i,u,_,_,⟨t,_,_,fresh,_,initialized⟩,_⟩ := ok
  exact ⟨i,t,u,fresh,initialized⟩

end JsProof.Test262.IteratorInvalidInner
