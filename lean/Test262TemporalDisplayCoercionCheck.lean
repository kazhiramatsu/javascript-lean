import Test262TemporalDisplayCoercionRead

/-!
The object conversion has a string hint. Prove the exact two events,
consume the observer's reply as the precision and compute the final text
from the original payload. No Number conversion is available in this branch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CoerceOption (Sample Plan negatives fault)
open Objects.Temporal.Options (Field ascii)
open TemporalStringOption (Clear Walk Entry Bound Setup)
open TemporalRound (Point Converted)
open TemporalInvalid (Realm Site)
open TemporalTypes (Global TypeErrorInfo)
open TemporalLex (take word string arrow Reader)
variable {p : Program} {a : Point} {r : Realm} {e : TypeErrorInfo} {i : ObjectId}
variable {S : Type} {strict : Bool} {w t z : World S}

def check (p : Program) :=
  p.source.site.target.admitted && TemporalStringOption.utcOnly p.input &&
  p.source.plan.valid p.input.family p.source.bag p.reply &&
  decide (p.reply = ascii "auto") && (TemporalRound.prepare p.input).any fun a =>
    decide (a.offset = 0) && TemporalFractionalDigits.render a.payload p.result .auto

structure Checked (p : Program) (a : Point) : Prop where
  listed : p.source.site.target.Listed
  zone : TemporalStringOption.utcOnly p.input = true
  order : CoerceOption.Valid p.source.plan p.input.family p.source.bag p.reply
  reply : p.reply = ascii "auto"
  config : TemporalFractionalDigits.digits (.primitive (.text p.reply)) = some .auto
  initial : Converted p.source.input a
  utc : a.offset = 0
  result : TemporalFractionalDigits.Displayed a.payload p.result .auto

theorem checked (ok : check p = true) : ∃ a, Checked p a := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨listed,utc⟩,order⟩,reply⟩,display⟩ := ok
  cases init : TemporalRound.prepare p.input with
  | none => rw [init] at display; cases display
  | some a =>
    rw [init] at display
    obtain ⟨zero,print⟩ := Bool.and_eq_true_iff.mp display
    refine ⟨a,TemporalBuiltin.listed listed,utc,CoerceOption.valid order,reply,?_,
      TemporalRound.converted init,of_decide_eq_true zero,TemporalFractionalDigits.displayed print⟩
    rw [reply]
    rfl

structure Observed (strict : Bool) (r : Realm) (p : Program) (a : Point)
    (i : ObjectId) (w z : World S) : Prop where
  reads : Entry strict r p.source a none i [] .observer w z
  converts : CoerceOption.Accepted p.source.plan p.source.bag p.reply
  trace : Sample.observer.trace.map (TemporalStringOption.diagnostic .fractionalSecondDigits) =
    TemporalStringOption.expected .fractionalSecondDigits
  print : TemporalFractionalDigits.Displayed a.payload p.result .auto
  bound : TemporalStringPrecision.Bound strict "result" (.primitive (.text p.result))
  assertion : Harness.Returns (some true) (.text p.result) (.text p.result)

theorem observe (strict : Bool) (g : Global r e p.source.site w) (clean : Clear r w)
    (ctx : Bound r w p.source a none i []) (h : Checked p a) :
    ∃ z, Observed strict r p a i w z ∧ w.extendsHeap z := by
  obtain ⟨z,call,wz⟩ := TemporalStringOption.enter strict g clean ctx .observer
  exact ⟨z,⟨call,CoerceOption.accepted h.order,rfl,h.result,
    TemporalStringPrecision.bound _ _ _,.sameValue ((Harness.same_iff _ _).mpr rfl)⟩,wz⟩

end JsProof.Test262.TemporalDisplayCoercion
