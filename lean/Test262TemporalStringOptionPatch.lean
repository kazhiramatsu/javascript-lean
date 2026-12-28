import Test262TemporalStringOptionAdd

/-!
Interpret a PlainDateTime in UTC, or prepare a numeric partial record
before reading the options. Only ISO and UTC defaults are admitted.
The result retains the unchanged fields and constrains invalid dates.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point)
open TemporalTypes (Part)
open Rounding (Civil)

def policy (b : CoerceOption.Bag) (x : Text) : Bool :=
  match b.field with
  | .overflow => decide (x = ascii "constrain")
  | .offset => decide (x = ascii "prefer")
  | .disambiguation => decide (x = ascii "compatible")
  | _ => false

def change (p : Program) (a : Point) (extra : InputArg) (exp : Expected) :=
  utcOnly p.input && decide (a.offset = 0) && policy p.bag p.reply &&
  match extra with
  | .utc =>
    match a.payload with
    | .dateTime d t =>
      let v := Payload.zonedUTC (d.utc t)
      v.valid && exp.check v
    | _ => false
  | .fields k n =>
    (Constrain.toCivil a.payload).any fun c =>
      (TemporalDefault.fields a.payload.family true (record k n) c).any exp.check

inductive Interpreted (a : Point) : InputArg → Payload → Prop where
  | zone {d t} : a.payload = .dateTime d t → validInstant (d.utc t) = true →
      Interpreted a .utc (.zonedUTC (d.utc t))
  | fields {k n c v} : Constrain.toCivil a.payload = some c →
      TemporalDefault.Regulated a.payload.family true (record k n) c v →
      Interpreted a (.fields k n) v

structure Changed (p : Program) (a : Point) (extra : InputArg) (exp : Expected)
    (v : Payload) : Prop where
  iso : utcOnly p.input = true
  offset : a.offset = 0
  options : policy p.bag p.reply = true
  value : Interpreted a extra v
  observed : SeenResult exp v

variable {p : Program} {a : Point} {extra : InputArg} {exp : Expected} {v : Payload}

theorem changed (ok : change p a extra exp = true) : ∃ v, Changed p a extra exp v := by
  obtain ⟨pre,test⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨early,policy⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨zone,offset⟩ := Bool.and_eq_true_iff.mp early
  have off := of_decide_eq_true offset
  cases extra with
  | utc =>
    dsimp only at test
    split at test
    · next d t eq =>
      obtain ⟨valid,h⟩ := Bool.and_eq_true_iff.mp test
      exact ⟨_,zone,off,policy,.zone eq valid,observed h⟩
    · cases test
  | fields k n =>
    cases civil : Constrain.toCivil a.payload <;> rw [civil] at test
    · cases test
    rename_i c
    simp only [Option.any_some] at test
    cases result : TemporalDefault.fields a.payload.family true (record k n) c <;> rw [result] at test
    · cases test
    exact ⟨_,zone,off,policy,.fields civil (TemporalDefault.regulated result),observed test⟩

theorem Changed.valid (h : Changed p a extra exp v) : v.valid = true := by
  cases h.value with
  | zone _ valid => exact valid
  | fields _ result => exact result.result.valid

def Test.admits (f : Family) : Test → Prop
  | .change (.fields k n) _ => TemporalTypes.scan (record k n) (TemporalTypes.order true f) = some .proceed
  | _ => True

theorem Changed.admits (h : Changed p a extra exp v) (family : a.payload.family = p.input.family) :
    Test.admits p.input.family (.change extra exp) := by
  cases h.value with
  | zone => exact True.intro
  | fields _ result =>
    rw [← family]
    exact result.scan

end JsProof.Test262.TemporalStringOption
