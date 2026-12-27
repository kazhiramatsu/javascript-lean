import Test262ClassForbidden

/-!
A configurable ordinary own data property with an unrelated value detects
all failures of the guarded numeric assertion in the projected model.
This witness belongs to the optional extension space for sloppy Scripts.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Restricted
open Values

def alternative := Own.present .data true .other

theorem alternative_allowed (methodStrict : Bool) : alternative.Allowed false methodStrict :=
  by
    constructor
    · intro eq; cases eq
    · intro _ eq; cases eq

theorem alternative_strict (methodStrict : Bool) : ¬alternative.Allowed true methodStrict := by
  intro allowed
  cases allowed.1 rfl

theorem Indirect.detect {b : Indirect}
    (passed : (b.execute alternative).Passed b.expected) : b.check = true := by
  cases verify : b.verify with
  | false => rw [check,verify]; rfl
  | true =>
    have comparison : (b.execute alternative).compare = true := verify
    have equal := passed.1 comparison
    change (b.updated alternative).query = .number b.expected at equal
    rw [updated] at equal
    cases enabled : b.enabled with
    | false => rw [enabled] at equal; cases equal
    | true =>
      rw [enabled] at equal
      rw [check,verify,enabled]
      change decide (b.change.assigned = some b.expected) = true
      apply decide_eq_true
      cases changed : b.change with
      | leave => rw [changed] at equal; cases equal
      | value n | getter n =>
        rw [changed] at equal
        exact congrArg some (Answer.number.inj equal)

theorem Indirect.uniform_iff (b : Indirect) :
    b.check = true ↔ ∀ host, Own.query host ≠ .active →
      (b.execute host).Passed b.expected := by
  constructor
  · exact Indirect.correct
  · intro all
    exact detect (all alternative (by intro eq; cases eq))

theorem Indirect.counterexample {b : Indirect} (bad : b.check = false) :
    ¬(b.execute alternative).Passed b.expected := by
  intro passed
  have ok := detect passed
  rw [bad] at ok
  cases ok

theorem Program.sloppy_iff (p : Program) : p.check = true ↔ p.Success false := by
  constructor
  · intro h; exact p.success h false
  · intro all
    have proof := all.2 alternative (alternative_allowed _)
    rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨⟨⟨proof.names,(enters_iff _ _).mpr proof.invocation⟩,
      decide_eq_true proof.exactRange⟩,decide_eq_true proof.count⟩,?_⟩
    have assertion := proof.assertions
    cases probe : p.probe with
    | direct k expected =>
      rw [probe,Probe.Passed,p.method.not_own] at assertion
      subst expected
      rfl
    | indirect b =>
      rw [probe,Probe.Passed] at assertion
      exact Indirect.detect assertion

theorem Program.standard {p : Program} (ok : p.check = true) :
    Finished p .absent := (p.success ok false).1

theorem Program.strict_host {p : Program} {host : Own}
    (allowed : host.Allowed true p.method.strict) :
    host = .absent := allowed.1 rfl
end JsProof.Test262.Classes.Restricted
