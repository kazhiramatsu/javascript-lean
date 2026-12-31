import Test262FunctionBuiltinLengthRead

/-! Accepted assertions follow from each edit and the iterator's checked final exhaustion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

def check (p : Program) :=
  decide (p.targets.length ≤ 3) && (walk p.expectations p.targets (start p.targets)).isSome

def Verified (p : Program) :=
  Tables ∧
  Arrays.literal (some 3) ((refs p.targets).map some) = some (arrayOf p.targets) ∧
  ∃ t, Loop p.expectations p.targets (start p.targets) t

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨len,done⟩ := Bool.and_eq_true_iff.mp ok
  have bound : p.targets.length ≤ Arrays.maxLength :=
    Nat.le_trans (of_decide_eq_true len) (by decide)
  refine ⟨tables,?_,?_⟩
  · unfold Arrays.literal arrayOf refs
    simp only [List.length_map,ite_eq_left bound]
  · cases step : walk p.expectations p.targets (start p.targets) with
    | none => rw [step] at done; cases done
    | some t => exact ⟨t,looped step⟩

end JsProof.Test262.FunctionBuiltinLength
