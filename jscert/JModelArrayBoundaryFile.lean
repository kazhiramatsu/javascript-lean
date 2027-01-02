import JModelArrayBoundaryTag
import Test262ArrayBoundaryProgram

/-!
One parser distinguishes prototype growth and a failed push. Neither
branch assumes the other one's extension state or a particular factory.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ArrayBoundaryVM
open Objects Test262
open Objects.Arrays.Locked (realm)
open Integrity (close)
open Objects.Assign (indexKey)

theorem first_failure {p : ArrayBoundary.Push} {f : ArrayLocked.Factory}
    (ok : All p) (member : f ∈ p.factories) (index : f.size < Arrays.maxLength)
    {S : Type} (s : S) (call : Calls S) :
    ∃ o, ArrayLocked.Made f o ∧
      let h := realm s (close o)
      let v := Objects.Value.primitive p.value
      ArrayLengthVM.Run (ArrayLockVM.prevent 2) (realm s o) (.normal true,h) ∧
      ArrayIndexVM.Write call h 2 (indexKey f.size) v (.object 2) h.nodes.length (.normal false,h) ∧
      (close o).own (indexKey f.size) = none ∧
      Trace (Flow.EditSchedule.walk (methods call) [.put 2 f.size v,.resize 2 (f.size+1)]) h
        ⟨.typeError,h,[.put 2 f.size v]⟩ h := by
  obtain ⟨o,made,ready,works⟩ := ok.2.2.covers f member
  obtain ⟨locked,_,_,absent⟩ := works s call
  obtain ⟨failed,_,stopped,_⟩ := push_prefix ready index s call (.primitive p.value)
  exact ⟨o,made,locked,failed,absent,stopped⟩

def Checked : ArrayBoundary.Program → Prop
  | .push p => All p
  | .mutation p => Extended p

theorem checked_iff (p : ArrayBoundary.Program) : ArrayBoundary.Passed p ↔ Checked p := by
  cases p with
  | push => exact all_iff.symm
  | mutation => exact extended_iff.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W}
    {strict : Bool} {src : String} :
    ArrayBoundary.Pass strict src ↔
      Accepted sys s ArrayBoundary.lexAll ArrayBoundary.parse strict src Checked :=
  Series.file checked_iff

end JsProof.JSCert.Registered.ArrayBoundaryVM
