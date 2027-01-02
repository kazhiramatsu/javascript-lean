import JModelArraySequenceItems
import JModelArraySequencePowers
import JModelSeries

/-!
Each parsed branch retains its own operational evidence. The last
comparison is recovered from the actual reads, without an additional
test on the result formula. The helper inspects two distinct allocations.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ArraySequenceVM
open Test262
open Objects.Arrays (maxLength)

def Execution : ArraySequence.Program → Prop
  | .items ctor xs n b =>
      2 ≤ xs.length ∧ xs.length ≤ maxLength ∧ n ≤ xs.length ∧ Items ctor xs n b
  | .constructor b => Probed b
  | .powers n m => n ≤ 32 ∧ 0 < m ∧ m ≤ n ∧ SparsePass n m

theorem run_iff {p : ArraySequence.Program} :
    Execution p ↔ p.conditions ∧ p.execution := by
  cases p with
  | items ctor xs n b =>
    constructor
    · rintro ⟨multi,small,fit,ran⟩
      have bound := Nat.le_trans fit (Nat.le_trans small (by decide : maxLength ≤ 2^53))
      exact ⟨⟨multi,small,fit,items_result ran small fit⟩,(items_iff bound).mp ran⟩
    · rintro ⟨⟨multi,small,fit,_⟩,ok⟩
      have bound := Nat.le_trans fit (Nat.le_trans small (by decide : maxLength ≤ 2^53))
      exact ⟨multi,small,fit,(items_iff bound).mpr ok⟩
  | constructor b =>
    constructor
    · intro ran
      have seen := probed_iff.mp ran
      exact ⟨ArraySequence.probe_iff.mpr seen,seen⟩
    · exact fun ok => probed_iff.mpr ok.2
  | powers n m =>
    constructor
    · rintro ⟨small,positive,read,ran⟩
      exact ⟨⟨small,positive,read⟩,(sparse_iff small read).mp ran⟩
    · rintro ⟨⟨small,positive,read⟩,ran⟩
      exact ⟨small,positive,read,(sparse_iff small read).mpr ran⟩

def Checked (helper : Bool) (p : ArraySequence.Program) :=
  p.helper = helper ∧ Execution p

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {helper strict : Bool} {src : String} :
    ArraySequence.Pass helper strict src ↔
      Accepted sys s ArraySequence.lexAll ArraySequence.parse strict src (Checked helper) :=
  Series.file fun _ => and_congr Iff.rfl run_iff.symm

end JsProof.JSCert.Registered.ArraySequenceVM
