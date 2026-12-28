import Test262AnnexPropertyRead
import Test262CompletionsValue

/-!
Supplementary completion comparison, independent of the primary checks. B.3.2.3 ends the replacement declaration algorithm with “Return unused”. For the displayed result only, fresh_display explicitly assumes the empty completion slot of 15.2.6. This is never treated as a JavaScript value or a premise of pass_sloppy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexProperty
open AnnexEval (Form)
open Completions (returned empty)

def enclose (form : Form) (declaration : Completions.Completion) : Completions.Completion :=
  match form with
  | .block => declaration
  | .selectedCase | .fallback => declaration.fill (some .undef)
  | _ => declaration.withUndefined

/-- Both successful descriptor calls yield true. A final external call
replaces eval's value. In an eval-only Script, a block propagates the
declaration's normal completion. A selected if or switch fills any empty
value slot with undefined before the containing StatementList runs. -/
def displayed (k : Initial) (form : Form) (declaration : Completions.Completion) :=
  let verified := returned (.bool true)
  let evaluated := Completions.append verified (enclose form declaration)
  if k.prior then Completions.append evaluated verified else evaluated

theorem prior_display {k : Initial} (prior : k.prior = true) (form : Form) (value) :
    displayed k form ⟨.normal,value⟩ = returned (.bool true) := by
  rw [displayed,prior]
  cases form <;> cases value <;> rfl

theorem fresh_display {declaration : Completions.Completion} (emptySlot : declaration = empty)
    (form : Form) :
    displayed .fresh form declaration =
      (match form with
      | .block => returned (.bool true)
      | _ => Completions.undefined) := by
  rw [emptySlot]
  cases form <;> rfl

theorem fresh_nonempty (form : Form) (v) :
    displayed .fresh form (returned v) = returned v := by
  cases form <;> rfl

end JsProof.Test262.AnnexProperty
