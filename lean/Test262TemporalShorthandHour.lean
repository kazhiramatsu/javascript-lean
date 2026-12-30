import Test262TemporalShorthandLoop

/-!
The call is evaluated even though its value is not used by another
expression. On the total path there is no output object allocation.
Every successful round must produce a valid new Temporal payload.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShorthand
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Live Site MemberLookup Enters)
open TemporalPrecision (Pristine Bag Seen)
open TemporalOptions (fieldKey)
open TemporalStringPrecision (Bound bound)
open TemporalLex (Reader take word string arrow)
open Objects.Temporal.Options (Measure Group Field)
open Resolution (singular plural names guard_true)
open TemporalInvalid (Op)
open TemporalRoundUnits (Added)

def hour := ascii "hour"
def nanos : Nat := 3600000000000

/-- The largest unit is the existing hour, so no calendar is needed.
Total divides on the exact coordinate before rounding to binary64. -/
def passes (q : Shape) (p : Point) : Bool :=
  match q,p.payload with
  | .point,_ => (TemporalRoundUnits.round p hour).isSome
  | .duration,.duration d => (Render.roundTime false .halfExpand .hour d).isSome
  | .total,.duration d => Render.clockOnly d
  | _,_ => false

inductive Result where
  | object (slot : Payload)
  | number (n : Number)

inductive Answer : Shape → Point → Result → Prop where
  | round {p y} : TemporalRoundUnits.Answer p hour y → Answer .point p (.object y)
  | duration {d v off} :
      Render.ClockResult false .halfExpand .hour d v →
      Answer .duration ⟨.duration d,off⟩ (.object (.duration v))
  | total {d : Duration} {n off} :
      Render.clockOnly d = true →
      Decimal.Rounded (decide (d.normalized < 0)) d.normalized.natAbs nanos n →
      Answer .total ⟨.duration d,off⟩ (.number n)

variable {q : Shape} {p : Point} {y : Payload}

theorem Answer.valid (a : Answer q p (.object y)) : y.valid = true := by
  cases a with
  | round h => exact h.valid
  | duration h => exact h.valid

theorem answer (ok : passes q p = true) : ∃ r, Answer q p r := by
  cases q with
  | point =>
    cases h : TemporalRoundUnits.round p hour with
    | none => simp only [passes] at ok; rw [h] at ok; cases ok
    | some y => exact ⟨_,.round (TemporalRoundUnits.answer h)⟩
  | duration =>
    obtain ⟨x,off⟩ := p
    cases x <;> try cases ok
    next d =>
      cases h : Render.roundTime false .halfExpand .hour d with
      | none => simp only [passes] at ok; rw [h] at ok; cases ok
      | some y => exact ⟨_,.duration (Render.rounded h)⟩
  | total =>
    obtain ⟨x,off⟩ := p
    cases x <;> try cases ok
    next d =>
      obtain ⟨y,h⟩ := Decimal.ofRatio_total (decide (d.normalized < 0)) d.normalized.natAbs
        (by decide : 0 < nanos)
      exact ⟨_,.total ok ((Decimal.ofRatio_iff _ _ _ _).mp h)⟩

end JsProof.Test262.TemporalShorthand
