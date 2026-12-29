import Test262IteratorGuestHelperRun

/-! Both destructuring loops traverse the same immutable method
matrix. Carry the heap, including the suspended helpers from the
first loop, into the second loop. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuestHelper
open Objects
open IteratorTrace (Memory)
open IteratorGuest (Bound loop Each each Matrix matrix prepared)

def setup (p : Program) : Option (List Bound × Memory) := do
  let h ← declare
  matrix h p.rows

theorem ready {p bs h} (ok : setup p = some (bs,h)) :
    ∃ t, Declared t ∧ Matrix t p.rows bs h := by
  unfold setup at ok
  obtain ⟨t,base,done⟩ := Assign.bind_some_iff.mp ok
  exact ⟨t,declared base,prepared done⟩

def execute (p : Program) : Option Memory := do
  let (bs,h) ← setup p
  let t ← loop (trial p .next) bs h
  loop (trial p .leave) bs t

def check (p : Program) := (execute p).isSome

def Verified (p : Program) :=
  ∃ s bs h t u, Declared s ∧ Matrix s p.rows bs h ∧
    Each (Tried p .next) bs h t ∧ Each (Tried p .leave) bs t u

theorem executed {p u} (ok : execute p = some u) : Verified p := by
  unfold execute at ok
  obtain ⟨⟨bs,h⟩,made,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨t,first,second⟩ := Assign.bind_some_iff.mp more
  obtain ⟨s,decl,grid⟩ := ready made
  exact ⟨s,bs,h,t,u,decl,grid,each tried first,each tried second⟩

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases e : execute p with
  | none => rw [e] at ok; cases ok
  | some => exact executed e

end JsProof.Test262.IteratorGuestHelper
