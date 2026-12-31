import Test262TemporalHelpers
import ObjectTemporalProjectionLaws
import ObjectTemporalRenderFields

/-!
The two abbreviated ISO types retain a reference field. The harness requests the calendar annotation and converts the year or day extracted by split and slice to a Number. The accepted fragment checks nonempty ASCII digits and an exact Number. Normalize only for the helper's public-field comparison.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalReplica
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalHelpers (Helper)
open Projection (Scalar)

def annotated (d : Date) : Text := Render.date d ++ ascii "[u-ca=iso8601]"

def cut (xs : Text) := xs.takeWhile (· != 45)
def after (xs : Text) := (xs.dropWhile (· != 45)).drop 1

def yearText (d : Date) := cut (annotated d)

def dayText (d : Date) :=
  (cut (after (after ((annotated d).drop 1)))).take 2

def readInt (xs : Text) : Option Int := do
  guard (!xs.isEmpty)
  let (n,[]) ← ISO.digits xs.length 0 xs | none
  return n

structure Parsed (xs : Text) (z : Int) : Prop where
  nonempty : xs.isEmpty = false
  digits : ∃ n, ISO.Digits xs.length 0 xs n [] ∧ z = Int.ofNat n
  number : (Literal.integer z).Exact

def number (xs : Text) (z : Int) :=
  decide (readInt xs = some z) && (Literal.integer z).safe

theorem parsed {xs z} (ok : number xs z = true) : Parsed xs z := by
  simp only [number,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨hit,safe⟩ := ok
  have exactNum := Literal.exact_value safe
  unfold readInt at hit
  cases empty : xs.isEmpty with
  | true => rw [empty] at hit; cases hit
  | false =>
    rw [empty] at hit
    change (ISO.digits xs.length 0 xs >>= _) = some z at hit
    cases h : ISO.digits xs.length 0 xs with
    | none => rw [h] at hit; cases hit
    | some pair =>
      obtain ⟨n,tail⟩ := pair
      rw [h] at hit
      cases tail with
      | cons => cases hit
      | nil =>
        cases hit
        exact ⟨empty,⟨_,ISO.digits_iff.mp h,rfl⟩,exactNum⟩

def erased : Payload → Payload
  | .monthDay d => .monthDay {d with year := 1972}
  | .yearMonth d => .yearMonth {d with day := 1}
  | v => v

def checkRef : Payload → Option Int → Bool
  | .monthDay d,some y => decide (d.year = y) && number (yearText d) y
  | .yearMonth d,some n => decide (Int.ofNat d.day = n) && number (dayText d) n
  | .monthDay _,none | .yearMonth _,none => false
  | _,r => r.isNone

def Reference : Payload → Option Int → Prop
  | .monthDay d,r => r = some d.year ∧ Parsed (yearText d) d.year
  | .yearMonth d,r => r = some (Int.ofNat d.day) ∧ Parsed (dayText d) d.day
  | _,r => r = none

theorem reference {v : Payload} {r : Option Int} (ok : checkRef v r = true) :
    Reference v r := by
  cases v <;> cases r <;> try cases ok <;> rfl
  all_goals
    simp only [checkRef,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨rfl,read⟩ := ok
    exact ⟨rfl,parsed read⟩

end JsProof.Test262.TemporalReplica
