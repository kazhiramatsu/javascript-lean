import ObjectIntlDurationLayout
import ObjectIntlRoundDecimal
import ObjectCompoundPower

/-!
Pinned testIntl.js durationToFractional, seconds branch. BigInt division truncates toward zero. Preserve the sign of the actual quotient string, including the absence of a minus sign for a zero quotient. Reparse the trimmed text as StringIntlMV without rounding to binary64.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Values (Text Number)
open JsProof.Test262.NumberOps (Exact)
open Compound.Power (Engine ExactAt)
open Iteration.Proposal (integer integral)
set_option exponentiation.threshold 4096

namespace Helper

def aggregate (d : Record) :=
  d.nanoseconds + d.seconds * 1000000000 +
    d.milliseconds * 1000000 + d.microseconds * 1000

def lower (d : Record) :=
  decide (d.milliseconds ≠ 0 ∨ d.microseconds ≠ 0 ∨ d.nanoseconds ≠ 0)

def strip (xs : Text) : Text := (xs.reverse.dropWhile (fun x => x == 48)).reverse
def decimal (e n : Int) : Text :=
  let q := n.tdiv e
  let r := Round.decimal (Int.natAbs (n.tmod e))
  let digits := strip (List.replicate (9-r.length) 48 ++ r)
  Round.signed (decide (q < 0)) (Round.decimal q.natAbs ++ Round.point digits)

def parsed (s : Text) : Option Int := do
  let x ← Round.parse s
  guard (x.places ≤ 9)
  let magnitude : Int := ↑(x.coefficient * 10^(9-x.places))
  return if x.negative then -magnitude else magnitude

theorem exact {s : Text} {z : Int} (ok : parsed s = some z) :
    ∃ x, Round.Exact s x ∧ x.places ≤ 9 ∧
    z = (if x.negative then -(↑(x.coefficient * 10^(9-x.places)) : Int)
      else ↑(x.coefficient * 10^(9-x.places))) := by
  rw [parsed] at ok
  obtain ⟨x,hit,ok⟩ := Assign.bind_some_iff.mp ok
  refine ⟨x,Round.parsed hit,?_⟩
  by_cases bound : x.places ≤ 9
  · rw [guard,ite_eq_left bound] at ok
    cases ok; exact ⟨bound,rfl⟩
  · rw [guard,ite_eq_right bound] at ok
    cases ok

def secondsAt (e : Int) (d : Record) :=
  if lower d then parsed (decimal e (aggregate d)) else some (d.seconds * billion)

def engineAt (e : Engine) (d : Record) : Option Int := do
  if lower d then
    let width ← integer (.number (e (.ofNat 10) (.ofNat 9)))
    guard (width > 0)
    parsed (decimal width (aggregate d))
  else return d.seconds * billion

theorem scaleOK {e : Engine} {d : Record} (condition : lower d = true → ExactAt e 10 9) :
    engineAt e d = secondsAt billion d := by
  rw [engineAt,secondsAt]
  cases h : lower d with
  | false => rfl
  | true =>
    rw [show e (.ofNat 10) (.ofNat 9) = .ofNat 1000000000 from condition h]
    have integerStep : integer (.number (.ofNat 1000000000)) = some billion := by rfl
    rw [integerStep];rfl

theorem counted {d : Record} {z : Int} (nonzero : lower d = true)
    (ok : secondsAt billion d = some z) :
    ∃ x, Round.Exact (decimal billion (aggregate d)) x := by
  rw [secondsAt,ite_eq_left nonzero] at ok
  obtain ⟨x,hit,_⟩ := exact ok
  exact ⟨x,hit⟩

end Helper

end JsProof.Objects.Intl.Duration.Render
