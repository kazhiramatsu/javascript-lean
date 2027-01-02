import JModelGeneratorNames
import JModelGeneratorArguments

/-!
The parser selects the initial heap and the scope observation. The
arguments profile requires sloppy Script mode. Setter checks keep the
actual reference strictness separately from the immutable binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorCaptureFile
open AsyncMachine Test262
open Flow.Linear (Cell)
open GeneratorCapture (Group Passed)
open GeneratorMeta (key)

variable {W : Type}

def executes (w : W) (strict : Bool) : GeneratorCapture.Program → Prop
  | .arguments p =>
    strict = false ∧
    ∃ u, Ends (Cell.right.embed (CaptureArguments.session p))
      (w,GeneratorCapture.Captured.begin) (GeneratorCapture.Captured.answer p) (w,u)
  | .named p =>
    ∃ es u, Ends (Cell.right.embed (CaptureCell.session strict p))
      (w,GeneratorCapture.Names.initial (key p.identifier)) es (w,u)

theorem executes_iff {w : W} {strict : Bool} {p : GeneratorCapture.Program} :
    executes w strict p ↔ Passed strict p := by
  cases p with
  | arguments p =>
    rw [executes,Passed,← CaptureArguments.checks]
    refine and_congr_right fun _ => exists_congr fun _ => ?_
    rw [preserved,and_iff_right rfl]
  | named p =>
    rw [executes,Passed,← CaptureCell.checks]
    refine exists_congr fun _ => exists_congr fun _ => ?_
    rw [preserved,and_iff_right rfl]

theorem file {Q R : Type} {sys : Flow.System W Q R} {w : W}
    {group : Group} {mode : Bool} {src : String} :
    GeneratorCapture.Pass group mode src ↔
    Accepted sys w GeneratorCapture.lexAll GeneratorCapture.parse mode src
      (fun p => p.group = group ∧ executes w mode p) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => executes_iff.symm

end JsProof.JSCert.Registered.GeneratorCaptureFile
