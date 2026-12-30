import Test262IntlDurationComponentsUnits
import Test262RoundMV

/-!
Public NumberFormat receives a decimal Number literal. Prove the ECMAScript rounding and its decimal spelling before invoking the exact-decimal path in ECMA-402 §16.5.16. DurationFormat instead reads the original integer fields and specifies both fraction limits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationComponents
open Values Objects


open Intl.Duration Intl.Duration.Render
open IntlDurationPattern (direct)
open Intl.Options (ascii)

def literalOf (x : Intl.Round.Decimal) : RoundMV.Literal :=
  ⟨x.negative,x.coefficient,-Int.ofNat x.places⟩

def sourceNumber (s : Text) : Option Number :=
  (Intl.Round.parse s).bind (fun x => RoundMV.evaluate (literalOf x))

def numeric (r : Half) := (sourceNumber r.amount).getD .nan

def reference (r : Half) (v : Int) : NumberCall :=
  ⟨ascii "second",.numeric,v,false,false,some (0,r.width)⟩

def truncTrial (r : Half) (v : Int) : Trial :=
  ⟨.en,r.input,[("seconds",Styles.text "numeric"),
      ("fractionalDigits",.primitive (.number (.ofNat r.width)))],
    ⟨.short,[[.number (reference r v)]]⟩⟩

def checkHalf (r : Half) :=
  decide (r.width ≤ 9) && NumberText.Witness.accepts (numeric r) r.amount &&
    match sourceNumber r.amount,Helper.parsed r.amount with
    | some _,some v => verifyTrial (truncTrial r v)
    | _,_ => false

def Corresponding (r : Half) (v : Int) :=
  ∃ x, Intl.Round.Exact r.amount x ∧ x.places ≤ 9 ∧
    v = (if x.negative then -(↑(x.coefficient * 10^(9-x.places)) : Int)
      else ↑(x.coefficient * 10^(9-x.places)))

structure Numeric (r : Half) : Prop where
  width : r.width ≤ 9
  literalValue : ∃ x, Intl.Round.Exact r.amount x ∧ RoundMV.Stable (literalOf x) (numeric r)
  spelling : NumberText.render (numeric r) = some r.amount

def Truncated (r : Half) :=
  Numeric r ∧ ∃ v s, Corresponding r v ∧ Related (truncTrial r v) s ∧
    ∀ d : Cells.Data,
      render (Spec.parts (Cells.env d) (Spec.build colon s (direct r.input))) =
        (d.partition (Cells.canonical (reference r v))).flatMap NumberPart.value

theorem truncated {r} (ok : checkHalf r = true) : Truncated r := by
  rw [checkHalf,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨width,spell⟩,valid⟩ := ok
  cases src : sourceNumber r.amount with
  | none => rw [src] at valid;cases valid
  | some x =>
    rw [src] at valid
    have literalValue : Numeric r := by
      refine ⟨width,?_,NumberText.Witness.rendered spell⟩
      rw [numeric,src]
      obtain ⟨p,h,parsed⟩ := Assign.bind_some_iff.mp src
      exact ⟨p,Intl.Round.parsed h,RoundMV.evaluate_iff.mp parsed⟩
    cases v : Helper.parsed r.amount with
    | none => rw [v] at valid;cases valid
    | some z =>
      rw [v] at valid
      obtain ⟨s,support⟩ := successful (t:=truncTrial r z) valid
      refine ⟨literalValue,z,s,Helper.exact v,support,?_⟩
      intro d
      have e := support.assertion d colon (fun _ => rfl) (Cells.singleton ..)
      exact e.trans (Cells.one ..)

end JsProof.Test262.IntlDurationComponents
