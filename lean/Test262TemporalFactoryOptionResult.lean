import Test262TemporalFactoryOptionFields

/-!
Derive the returned payload from the branded argument, the parsed ISO
text or the prepared record. The expected value is consumed only by
the final observation. The returned object must have the factory brand.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

def value (f : Family) : Item → Option Payload
  | .temporal x =>
    if x.family = f then x.evaluate else none
  | .text x => (ISO.convert f x).map ISO.Reading.payload
  | .fields xs => fields f xs

inductive ValueOf (f : Family) : Item → Payload → Prop where
  | instanceOf {x : TemporalConstruct.Input} {v} : x.family = f →
      x.evaluate = some v → ValueOf f (.temporal x) v
  | iso {x y} : ISO.convert f x = some y → ValueOf f (.text x) y.payload
  | record {xs v} : FromFields xs f v → ValueOf f (.fields xs) v

variable {f : Family} {x : Item} {v : Payload} {q : Trial}

theorem derived (ok : value f x = some v) : ValueOf f x v := by
  cases x with
  | temporal i =>
    rw [value] at ok
    split at ok
    · exact .instanceOf (by assumption) ok
    · cases ok
  | text s =>
    rw [value] at ok
    cases hit : ISO.convert f s <;> rw [hit] at ok <;> cases ok
    exact .iso hit
  | fields xs => exact .record (record ok)

def test (f : Family) (q : Trial) (x : Item) :=
  factoryOK f x && (value f x).any fun v =>
    decide (v.family = f) && v.valid && q.exp.check v

structure Checked (f : Family) (q : Trial) (x : Item) (v : Payload) : Prop where
  supported : factoryOK f x = true
  computes : value f x = some v
  selected : ValueOf f x v
  family : v.family = f
  valid : v.valid = true
  expected : TemporalStringOption.SeenResult q.exp v

theorem checked (ok : test f q x = true) : ∃ v, Checked f q x v := by
  obtain ⟨input,h⟩ := Bool.and_eq_true_iff.mp ok
  cases eq : value f x <;> rw [eq] at h
  · cases h
  obtain ⟨good,observed⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨brand,valid⟩ := Bool.and_eq_true_iff.mp good
  exact ⟨_,input,eq,derived eq,of_decide_eq_true brand,valid,TemporalStringOption.observed observed⟩

theorem Checked.unique {a b} (h : Checked f q x a) (g : Checked f q x b) : a = b :=
  Option.some.inj (h.computes.symm.trans g.computes)

end JsProof.Test262.TemporalFactoryOption
