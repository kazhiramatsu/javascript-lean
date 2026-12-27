import Test262RegExpWordStart

/-! compareIterator consumes the final done result. The next request
in the script is independent and must allocate another result.
Its value and done reads refer to that new result. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWordIterator
open Objects
open Strings.RegExpIteration (Match)
open Values (Text Datum)
open RegExpWord (Started Compared Applied intrinsic launch)

structure Program where
  subject : Text
  global : Bool
  tests : List Match
  lastValue : Datum
  lastDone : Bool
  deriving Lean.ToExpr

def check (p : Program) :=
  Strings.allowed p.subject &&
    Strings.WordPattern.validate p.global p.subject (.ready 0) p.tests &&
    Harness.same .undef p.lastValue && p.lastDone

def Verified (p : Program) :=
  Started p.global p.subject ∧
    (∃ h u, Compared intrinsic p.global p.subject (.ready 0) (launch p.global).2 p.tests h ∧
      Applied intrinsic p.global p.subject .completed h Strings.WordPattern.done u) ∧
    Datum.undef = p.lastValue ∧ p.lastDone = true

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Harness.same_iff,
    Strings.allowed_iff] at ok
  obtain ⟨⟨⟨valid,tests⟩,returned⟩,done⟩ := ok
  exact ⟨RegExpWord.started _ valid,(RegExpWord.repeated_iff valid _).mp tests,returned,done⟩

end JsProof.Test262.RegExpWordIterator
