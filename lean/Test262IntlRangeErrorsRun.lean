import Test262IntlRangeErrorsRead

/-!
Run every protected call in sequence, with a common receiver and the
state remaining after earlier throws. Preserve exact exception classes,
including the distinction between the harness error and RangeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRangeErrors
open Values Objects


open Intl.Endpoints
open Scene (V Clock Stable Store)

def Response (clock : Clock) (s : Setup) (i : Nat) (h : Store) (r : Trial) :=
  run r.method s.slots (Scene.ops clock) Scene.rangeId h (.object s.receiver)
    (r.args.values clock i)

structure Correct (clock : Clock) (s : Setup) (i : Nat) (h : Store) (r : Trial) : Prop where
  sameService : r.method.service = s.service
  left : describes r.args.before = true
  right : describes r.args.after = true
  steps : TrialSteps r.method clock i h r.args.before r.args.after r.expected
  exact : Response clock s i h r = some (r.expected.out h)
  separate : ∀ e : Failure, e ≠ r.expected → Response clock s i h r ≠ some (e.out h)

theorem correct {r : Trial} {s : Setup} {h : Store} (live : Stable h)
    (evidence : r.check s = true) (clock : Clock) (i : Nat) : Correct clock s i h r := by
  rw [Trial.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at evidence
  have same := of_decide_eq_true evidence.1.1.1
  have steps := checked clock i live (of_decide_eq_true evidence.2)
  have branded : s.slots s.receiver r.method.service.name = true := by
    rw [same]; exact s.prepared.brand
  have done : Response clock s i h r = some (r.expected.out h) := by
    rw [Response,ready_iff branded,Arguments.padded]
    exact steps
  refine ⟨same,evidence.1.1.2,evidence.1.2,steps,done,?_⟩
  intro e other wrong
  exact other (Failure.distinct (Option.some.inj (wrong.symm.trans done)))

inductive Sequence (clock : Clock) (s : Setup) : Nat → Store → List Trial → Store → Prop where
  | done : Sequence clock s i h [] h
  | caught : Correct clock s i h r →
      Sequence clock s (i+2) (r.expected.after h) rest u →
      Sequence clock s i h (r::rest) u

theorem executed {rs : List Trial} {s : Setup} {h : Store} (live : Stable h)
    (checks : rs.all (Trial.check s) = true) (clock : Clock) (i : Nat) :
    ∃ u, Sequence clock s i h rs u ∧ Stable u := by
  induction rs generalizing i h with
  | nil => exact ⟨h,.done,live⟩
  | cons r rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at checks
    obtain ⟨u,ran,valid⟩ := ih (r.expected.stable live) checks.2 (i+2)
    exact ⟨u,.caught (correct live checks.1 clock i) ran,valid⟩

structure Passed (p : Program) : Prop where
  nonempty : p.trials ≠ []
  entered : p.setup.Prepared
  completed : ∀ clock, ∃ u, Sequence clock p.setup 0 p.setup.start p.trials u ∧ Stable u

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨?_,p.setup.prepared,fun clock => executed p.setup.prepared.stable ok.2 clock _⟩
  intro blank
  rw [blank] at ok
  cases ok.1

end JsProof.Test262.IntlRangeErrors
