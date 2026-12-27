import Test262FunctionForbidden

/-!
No extension of a false guarded equality can escape the general check.
The configurable witness is admissible for non-strict outer code only.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.FunctionRestricted
open Values

open Classes.Restricted (Probe Own Indirect Setup Suffix Change
  RestrictedKey bindingsOK alternative alternative_allowed)
theorem Program.detect {p : Program} (proof : Finished p alternative) :
    p.check = true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨⟨proof.names,(enters_iff _ _).mpr proof.invocation⟩,
    decide_eq_true proof.exactRange⟩,decide_eq_true proof.count⟩,?_⟩
  have assertion := proof.assertions
  cases probe : p.probe with
  | direct k expected =>
    rw [probe,checked,p.binding.not_own] at assertion
    subst expected
    rfl
  | indirect b =>
    rw [probe,checked] at assertion
    exact Indirect.detect assertion
theorem Program.sloppy_iff (p : Program) : p.check = true ↔ p.Success false := by
  constructor
  · intro h; exact p.success h false
  · intro all
    have proof := all.2 alternative (alternative_allowed _)
    exact Program.detect proof

theorem Program.standard {p : Program} (ok : p.check = true) :
    Finished p .absent := (p.success ok false).1

theorem Program.witness {p : Program} (bad : p.check = false) :
    ¬Finished p alternative := by
  intro proof
  have accepted := Program.detect proof
  rw [bad] at accepted
  cases accepted
end JsProof.Test262.FunctionRestricted
