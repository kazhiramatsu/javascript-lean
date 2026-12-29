import Test262StringCodeUnits

/-! The equality guard and the reciprocal can call the method on
different inputs. Their results are derived independently. The only
division rule needed is +1 divided by a signed zero. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCodeZero
open Objects
open Values (Number Text Datum)
open StringCodes (initial unit)

inductive Input where
  | number (x : Number)
  | cast (s : Text)
  deriving Repr, Lean.ToExpr

def resolve : Input → Option Number
  | .number x => some x
  | .cast s => NumericText.toNumber s

inductive Resolved : Input → Number → Prop where
  | number : Resolved (.number n) n
  | cast : StringCodes.Converted StringCalls.ops initial (.primitive (.text s))
      (.normal n,initial) → Resolved (.cast s) n

theorem resolved (ok : resolve x = some n) : Resolved x n := by
  cases x with
  | number => cases ok; exact .number
  | cast s =>
    apply Resolved.cast
    apply Strings.coerce_iff.mp
    change ((NumericText.toNumber s).map Objects.Completion.normal).map
      (fun r => (r,initial)) = _
    rw [resolve] at ok
    rw [ok]
    rfl

def actual (n : Number) := Datum.number (Number.ofNat (unit n))

def Read (x : Input) (d : Datum) :=
  ∃ n, Resolved x n ∧ StringCodeUnits.Read initial (StringCodeUnits.numberCall n) 0 d initial

theorem read (ok : resolve x = some n) : Read x (actual n) :=
  ⟨n,resolved ok,StringCodeUnits.roundtrip n⟩

def positive := Datum.number Number.posZero

inductive OneOver : Datum → Datum → Prop where
  | positive : OneOver (.number .posZero) (.number .posInfinity)
  | negative : OneOver (.number .negZero) (.number .negInfinity)

theorem reciprocal (zero : Harness.strict d positive = true) :
    OneOver d (Harness.reciprocalOfZero d) := by
  rcases Harness.different _ _ zero with rfl | ⟨rfl,bad⟩ | ⟨rfl,_⟩
  · exact .positive
  · cases bad
  · exact .negative

theorem positive_zero (zero : Harness.strict (actual n) positive = true) :
    actual n = .number .posZero ∧ OneOver (actual n) (.number .posInfinity) := by
  have rounded : (Number.ofNat (unit n)).isZero = true := by
    rcases Harness.different _ _ zero with eq | ⟨eq,bad⟩ | ⟨eq,_⟩
    · rw [Datum.number.inj eq]; rfl
    · cases bad
    · rw [Datum.number.inj eq]; rfl
  rw [actual,(Number.natural_zero_iff _).mp rounded]
  exact ⟨rfl,.positive⟩

structure Row where
  first : Input
  divisor : Input
  expected : Number
  deriving Repr, Lean.ToExpr

def test (r : Row) : Bool := Id.run do
  let some x := resolve r.first | return false
  if !Harness.strict (actual x) positive then return false
  let some y := resolve r.divisor | return false
  return Harness.strict (actual y) positive &&
    Harness.strict (Harness.reciprocalOfZero (actual y)) (.number r.expected)

def Passed (r : Row) :=
  ∃ a b q, Read r.first a ∧ (!Harness.strict a positive) = false ∧
    Read r.divisor b ∧ OneOver b q ∧ (!Harness.strict q (.number r.expected)) = false

theorem passed (ok : test r = true) : Passed r := by
  unfold test at ok
  cases e : resolve r.first with
  | none => rw [e] at ok; cases ok
  | some x =>
    rw [e] at ok
    dsimp only [Id.run,bind,pure] at ok
    split at ok
    next => cases ok
    next good =>
      cases f : resolve r.divisor with
      | none => rw [f] at ok; cases ok
      | some y =>
        rw [f] at ok
        obtain ⟨zero,eq⟩ := (Bool.and_eq_true ..).mp ok
        exact ⟨_,_,_,read e,Bool.eq_false_iff.mpr good,read f,reciprocal zero,by rw [eq];rfl⟩

abbrev Program := List Row

def check : Program → Bool
  | [] => true
  | x :: xs => test x && check xs

inductive Verified : Program → Prop where
  | done : Verified []
  | more : Passed x → Verified xs → Verified (x :: xs)

theorem verified (ok : check p = true) : Verified p := by
  induction p with
  | nil => exact .done
  | cons r rs ih =>
    rw [check,Bool.and_eq_true] at ok
    exact .more (passed ok.1) (ih ok.2)

end JsProof.Test262.StringCodeZero
