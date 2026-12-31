import Test262IntlTemporalLimitChecks
import Test262NumericTextRules

/-!
Temporal §15.6.4, FormatDateTimePattern. Convert the proleptic
year to the displayed year and the zero-indexed month to a month number.
Use the existing StringNumericLiteral grammar for unary plus. The
number parser and comparisons receive the exact same UTF-16 digits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open Values (Datum)

def adjusted (k : Step) : Int :=
  let p := parts k.kind k.high
  match k.column with
  | .year => if p.year ≤ 0 then 1 - p.year else p.year
  | .month => p.month + 1
  | .day => p.day

def numeral (k : Step) := decimal (adjusted k)

def numeric (k : Step) := Number.ofInt (adjusted k)

theorem result (k) : adjusted k = if k.low then alternative else k.amount := by
  rcases k with ⟨s,h,f⟩
  cases s <;> cases h <;> cases f <;> kernel_rfl

theorem parsed (k) : NumericText.toNumber (numeral k) = some (numeric k) := by
  rcases k with ⟨s,h,f⟩
  cases s <;> cases h <;> cases f <;> kernel_rfl

theorem decimalRule (k) : NumericText.Converts (numeral k) (numeric k) :=
  (NumericText.toNumber_iff ..).mp (parsed k)

theorem plus {S : Type} (ops : Strings.Ops S) (h k)
    (agree : ops.codec.parse (numeral k) = NumericText.toNumber (numeral k)) :
    Strings.toNumber ops h (.primitive (.text (numeral k))) = some (.normal (numeric k),h) := by
  change ((ops.codec.parse (numeral k)).map Completion.normal).map
    (fun v => (v,h)) = _
  rw [agree,parsed]
  rfl

inductive Compares (n : Number) : Int → Option Int → Prop
  | same : n.sameValue (.ofInt z) = true → Compares n z none
  | left : n.strictEqual (.ofInt z) = true → Compares n z (some b)
  | right : n.strictEqual (.ofInt z) = false →
      n.strictEqual (.ofInt b) = true → Compares n z (some b)

theorem agrees (k) :
    Compares (numeric k) k.amount (if k.low then some alternative else none) := by
  unfold numeric
  rw [result]
  cases h : k.low with
  | false =>
    exact .same (decide_eq_true rfl)
  | true =>
    have year : k.amount = -271821 := by
      rcases k with ⟨s,b,f⟩
      cases s <;> cases b <;> cases f <;> first | rfl | cases h
    rw [year]
    exact .right (by kernel_rfl) (by kernel_rfl)

end JsProof.Test262.IntlTemporalLimit
