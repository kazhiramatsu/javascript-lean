import Test262IntlSegmentOffsetRead
import Test262IntlSegmentOffsetZero
import Test262IntlSegmentOffsetOne
import Test262IntlSegmentOffsetLayout
import Test262IntlSegmentEdge

/-!
Reuse the exact conversion certificates independently of the parsed string. The one-offset script has a final direct sentence call in addition to the forEach variants.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOffset
open Values Objects


open IntlSegmentFields (Prepared good prepared selected modeWord)
open IntlSegmentEdge (choices options)
open Intl.Options.Choice (Initialized chosen)

def verify (one : Bool) (p : Program) :=
  decide (p.one = one) && good p.text && (!one || decide (p.text = fixture))

structure Passed (one : Bool) (p : Program) : Prop where
  typed : p.one = one
  locales : IntlCanonical.PassedRow .omitted []
  settings : ∀ g ∈ options one,
    Initialized .granularity (selected g) (modeWord (g.getD .grapheme))
  outer : IntlSegmentIndex.Visit.Holds (choices one) IntlSegmentIndex.Choice.valid
  last : one = true → Initialized .granularity (selected (some .sentence)) (modeWord .sentence)
  ready : Prepared p.text
  bounds : wanted one < p.text.length
  order : Ordered one
  indexes : ∃ vs, Rows one vs
  assertions : if one then oneFields p.text else zeroFields p.text

theorem verified {one p} (ok : verify one p = true) : Passed one p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨typed,good⟩,input⟩ := ok
  have data := prepared good
  refine ⟨typed,IntlCanonical.passed rfl,?_,IntlSegmentEdge.visits _,?_,data,?_,ordered one,?_,?_⟩
  · intro g _
    apply chosen
    rcases g with _|g
    · kernel_rfl
    · cases g <;> kernel_rfl
  · intro _;apply chosen;kernel_rfl
  · cases one with
    | false => exact data.validInput.2.1
    | true =>
      have h : p.text = fixture := of_decide_eq_true input
      rw [h];decide
  · cases one with
    | false => exact convertedZero
    | true => exact convertedOne
  · cases one with
    | false => exact first data.validInput.2.1
    | true =>
      have h : p.text = fixture := of_decide_eq_true input
      rw [h];exact second


def Pass (one : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed one p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {one : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify one p = true) (mode : Bool) : Pass one mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlSegmentOffset
