import Test262IteratorResultCopy

/-! Two traversals of the same immutable, dense array of functions.
The outer and inner choices are independent. No request resets the
heap or drops an iterator's already suspended state. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorRows.Grid
open Objects
open IteratorTrace (Memory)
open IteratorGuest (loop Each each)
open IteratorPlan (Apply)
open IteratorLazy (declare Declared declared methods Methods prepared)

abbrev Actions := ObjectId → Apply → Trial

def prepare (origin : Memory) (qs : List Apply) : Option (ObjectId × Memory) := do
  let (cls,h) ← declare origin none
  return (cls,← methods h qs)

def Prepared (origin : Memory) (qs : List Apply) (cls : ObjectId) (h : Memory) :=
  ∃ t, Declared origin none cls t ∧ Methods t qs h

theorem ready {origin qs cls h} (ok : prepare origin qs = some (cls,h)) :
    Prepared origin qs cls h := by
  obtain ⟨⟨c,t⟩,d,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,a,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨t,declared d,prepared a⟩

def row (f : Apply → Trial) (qs : List Apply) (a : Apply) := loop (f a) qs

def execute (origin : Memory) (qs : List Apply) (actions : Actions) : Option Memory := do
  let (cls,h) ← prepare origin qs
  loop (row (actions cls) qs) qs h

abbrev Relation := ObjectId → Apply → Apply → Memory → Memory → Prop

def Verified (origin : Memory) (qs : List Apply) (R : Relation) :=
  ∃ cls h u, Prepared origin qs cls h ∧ Each (fun a => Each (R cls a) qs) qs h u

theorem verified {origin qs} {R : Relation} {actions : Actions}
    (sound : ∀ {cls a b h t}, actions cls a b h = some t → R cls a b h t)
    (ok : (execute origin qs actions).isSome = true) : Verified origin qs R := by
  cases e : execute origin qs actions with
  | none => rw [e] at ok; cases ok
  | some u =>
    unfold execute at e
    obtain ⟨⟨cls,h⟩,made,all⟩ := Assign.bind_some_iff.mp e
    refine ⟨cls,h,u,ready made,each (f := row (actions cls) qs)
      (p := fun a => Each (R cls a) qs) ?_ all⟩
    intro a x y ran
    exact each (f := actions cls a) (p := R cls a) sound ran

end JsProof.Test262.IteratorRows.Grid
