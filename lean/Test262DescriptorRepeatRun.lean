import Test262DescriptorRepeatWrite

/-! Derive the values compared by the script from the two descriptor
objects in the same final heap. A successful comparison with true also
implies agreement on every field read by the comparator. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorRepeat
open Objects Values
open DescriptorCopies (Copy Saved save save_iff Compared compare_iff)
open DescriptorScripts (attributes)

structure Program where
  property : Text
  setup : Setup
  expected : Bool
  deriving Repr, Lean.ToExpr

def Program.key (p : Program) := Key.string p.property

def run (p : Program) : Option Bool := do
  let h ← prepare p.key p.setup
  let a ← save h 1 p.key
  let arg := argument p.setup a
  let t ← install arg.2 p.key arg.1
  let b ← save t 1 p.key
  if t.node a.id = some (attributes a.source) then
    DescriptorCopies.compare p.setup.mode (attributes a.source) (attributes b.source) p.setup.fields
  else none

def check (p : Program) := decide (run p = some p.expected)

def Verified (p : Program) : Prop :=
  ∃ h a t b, Prepared p.key p.setup h ∧ Saved h 1 p.key a ∧
    Installed (argument p.setup a).2 p.key (argument p.setup a).1 t ∧
    Saved t 1 p.key b ∧ a.id ≠ b.id ∧
    b.heap.node a.id = some (attributes a.source) ∧
    b.heap.node b.id = some (attributes b.source) ∧
    Compared p.setup.mode (attributes a.source) (attributes b.source) p.setup.fields p.expected

theorem verified {p} (ok : check p = true) : Verified p := by
  have ran : run p = some p.expected := of_decide_eq_true ok
  unfold run at ran
  obtain ⟨h,initialStep,rest⟩ := Assign.bind_some_iff.mp ran
  obtain ⟨a,first,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨t,step,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,last,done⟩ := Assign.bind_some_iff.mp rest
  have after := save_iff.mp last
  obtain ⟨o,lookup,own,allocated,fresh,later,frame⟩ := after
  by_cases unchanged : t.node a.id = some (attributes a.source)
  · rw [ite_eq_left unchanged] at done
    have ne : a.id ≠ b.id := by
      intro equal
      rw [equal,fresh] at unchanged
      cases unchanged
    exact ⟨h,a,t,b,prepared initialStep,save_iff.mp first,installed step,
      ⟨o,lookup,own,allocated,fresh,later,frame⟩,ne,frame _ _ unchanged,later,compare_iff.mp done⟩
  · rw [ite_eq_right unchanged] at done
    cases done

end JsProof.Test262.DescriptorRepeat
