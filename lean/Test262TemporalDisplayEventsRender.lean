import Test262TemporalDisplayEventsPlan

/-!
The test discards the formatted string. Require a concrete witness
anyway, including balance, rounding and the ISO readback for ordinary
strings. An explicit UTC time zone renders an Instant with the numeric
offset +00:00. Its civil components recover the rounded instant.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Events Hint Steps Reads events verify results)
open TemporalStringPrecision (Bound bound site)
open Objects.Temporal.Options (Field Step)
open Objects.Temporal.Rounding (Mode)
open StringPrecision (Setting Printed)

def next (c : Setting) (v : Payload) :=
  if c.precision = .auto then some v else Rounding.compute c.mode c.precision.measure 0 v

def ordinary (c : Setting) (v : Payload) : Option Text :=
  match v with
  | .duration d => StringPrecision.displayDuration c.precision c.mode d
  | _ => (next c v).bind (Render.encode c.precision)

def zoned (c : Setting) (v : Payload) : Option Text := do
  let .instant ns ← next c v | none
  if validInstant ns then
    (Rounding.utc ns).map fun t => Render.combined c.precision t ++ ascii "+00:00"
  else none

def rendered (c : Setting) (v : Payload) (zone : Bool) : Bool :=
  if zone then (zoned c v).isSome
  else (ordinary c v).any (StringPrecision.printValue c v)

inductive Exact (c : Setting) (v : Payload) : Bool → Text → Prop where
  | basic {s} : Printed c v s → Exact c v false s
  | offset {ns} {t : Rounding.Civil} :
      (c.precision = .auto ∧ v = .instant ns ∨
        c.precision ≠ .auto ∧ Rounding.Rounded c.mode c.precision.measure 0 v (.instant ns)) →
      validInstant ns = true → Rounding.utc ns = some t → t.epoch = ns →
      Exact c v true (Render.combined c.precision t ++ ascii "+00:00")

theorem printed {c v zone} (ok : rendered c v zone = true) :
    ∃ s, Exact c v zone s := by
  cases zone with
  | false =>
    change (ordinary c v).any (StringPrecision.printValue c v) = true at ok
    cases res : ordinary c v <;> rw [res] at ok
    · cases ok
    exact ⟨_,.basic (StringPrecision.printed ok)⟩
  | true =>
    change (zoned c v).isSome = true at ok
    unfold zoned at ok
    cases hit : next c v <;> rw [hit] at ok
    · cases ok
    rename_i out
    cases out <;> try cases ok
    rename_i ns
    dsimp only [Bind.bind,Option.bind] at ok
    split at ok
    case isFalse => cases ok
    rename_i valid
    cases date : Rounding.utc ns with
    | none =>
      rw [date] at ok
      cases ok
    | some t =>
      refine ⟨_,.offset ?_ valid date (Rounding.utc_exact date).2⟩
      unfold next at hit
      split at hit
      · exact .inl ⟨by assumption,Option.some.inj hit⟩
      · exact .inr ⟨by assumption,Rounding.computed hit⟩

end JsProof.Test262.TemporalDisplayEvents
