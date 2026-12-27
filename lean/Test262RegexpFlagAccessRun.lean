import Test262RegexpFlagInstance
import Test262RegexpFlagCall

/-! Whole-script proof over the observable projection. Successful
RegExp allocations extend the heap. A borrowed accessor has a fixed
outcome on every realization of its input and performs no writes.
The syntax-error assertion only observes the failed initialization. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagAccess
open Objects
open RegExpFlags (Flag)
open StringFlags (Literal create)

inductive Statement where
  | direct (rx : Literal) (f : Flag) (expected : Bool)
  | borrowed (f : Flag) (x : Receiver) (expected : Objects.Completion Objects.Value)
  | rejected (rx : Literal)
  deriving Repr, Lean.ToExpr

def Statement.check : Statement → Bool
  | .direct rx f yes => rx.valid && decide (rx.codes.contains f.unit = yes)
  | .borrowed _ x expected => decide (x.answer = expected)
  | .rejected rx => StringFlags.permits rx.body && !rx.valid

inductive Step (r : StringFlags.Realm) : Statement → StringFlags.Realm → Prop
  | direct {rx : Literal} : StringFlags.permits rx.body = true → Admissible rx.codes →
      Reads r rx f yes → Step r (.direct rx f yes) (create r rx.codes).2
  | borrowed {x : Receiver} : Extracted f → (∃ v, x.Denotes (fun _ => none) v) →
      Forwarded f x expected → Step r (.borrowed f x expected) r
  | syntaxError {rx : Literal} : StringFlags.permits rx.body = true →
      ¬ Admissible rx.codes → Step r (.rejected rx) r

theorem step {s : Statement} (valid : Standard r) (ok : s.check = true) :
    ∃ t, Step r s t ∧ Standard t := by
  cases s with
  | direct rx f yes =>
    rw [Statement.check,Bool.and_eq_true] at ok
    obtain ⟨ok,eq⟩ := ok
    obtain ⟨pattern,flags⟩ := (valid_iff rx).mp ok
    cases of_decide_eq_true eq
    exact ⟨_,.direct pattern flags (reads valid rx f),unchanged valid rx.codes⟩
  | borrowed f x expected =>
    cases of_decide_eq_true ok
    exact ⟨_,.borrowed (extracted f) (realized x) (forwarded f x),valid⟩
  | rejected rx =>
    rw [Statement.check,Bool.and_eq_true,Bool.not_eq_true'] at ok
    refine ⟨_,.syntaxError ok.1 ?_,valid⟩
    intro allowed
    have hit := (valid_iff rx).mpr ⟨ok.1,allowed⟩
    rw [ok.2] at hit
    cases hit

abbrev Program := List Statement

inductive Runs : StringFlags.Realm → Program → StringFlags.Realm → Prop
  | done : Runs r [] r
  | next : Step r s t → Runs t rest final → Runs r (s :: rest) final

theorem runs (valid : Standard r) (ok : xs.all Statement.check = true) :
    ∃ t, Runs r xs t ∧ Standard t := by
  induction xs generalizing r with
  | nil => exact ⟨_,.done,valid⟩
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨_,first,good⟩ := step valid ok.1
    obtain ⟨_,tail,last⟩ := ih good ok.2
    exact ⟨_,.next first tail,last⟩

def check (p : Program) := !p.isEmpty && p.all Statement.check
def Verified (p : Program) :=
  p.isEmpty = false ∧ ∃ t, Runs StringFlags.initial p t ∧ Standard t

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨ok.1,runs standard ok.2⟩

end JsProof.Test262.RegexpFlagAccess
