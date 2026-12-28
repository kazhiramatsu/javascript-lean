import ObjectTemporalObservedCause

/-!
Settings for the object forms of from and with. In particular the
offset policy for interpreting a date is different from the display
policy of toString. The observer uses an ordinary string conversion
for every required field. No calendar or time check can get ahead
of a successful read.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.FieldOrder
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field Step Group Measure ascii)
open Values (Number Text)

def settings : Family → List Field
  | .zonedDateTime => [.disambiguation,.offset,.overflow]
  | _ => [.overflow]

def collect (b : Bag) : List Field → Option (List Event)
  | [] => some []
  | k::ks => do
    let .text v ← fetch k b | none
    guard (supported k (.text v) && decide (preferred k = .text) &&
      decide (Options.read false v k = .next))
    let rest ← collect b ks
    return observe k (.text v) ++ rest

inductive Validated (b : Bag) : List Field → List Event → Prop where
  | nil : Validated b [] []
  | more {k v ks tail} : fetch k b = some (.text v) →
      supported k (.text v) = true → preferred k = .text →
      Options.read false v k = .next → Validated b ks tail →
      Validated b (k::ks) (observe k (.text v) ++ tail)

variable {b : Bag} {ks : List Field} {ev : List Event}

theorem validated_iff : collect b ks = some ev ↔ Validated b ks ev := by
  constructor
  · induction ks generalizing ev with
    | nil => intro ok; cases ok; exact .nil
    | cons k ks ih =>
      intro ok
      obtain ⟨v,hit,rest⟩ := Assign.bind_some_iff.mp ok
      cases v with
      | absent | natural => cases rest
      | text s =>
        obtain ⟨_,check,next⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨tail,remaining,eq⟩ := Assign.bind_some_iff.mp next
        cases eq
        unfold guard at check
        split at check
        · rename_i valid
          rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at valid
          exact .more hit valid.1.1 valid.1.2 valid.2 (ih remaining)
        · cases check
  · intro h
    induction h with
    | nil => rfl
    | more hit ok hint read _ ih =>
      rw [collect,hit]
      dsimp only [Bind.bind,Option.bind]
      rw [ok,hint,read]
      dsimp only [guard,decide_true,Bool.and_self,ite_true,Pure.pure,Option.bind]
      rw [ih]
      rfl

theorem Validated.order (h : Validated b ks ev) : ev.filterMap access = ks := by
  induction h with
  | nil => rfl
  | more _ _ _ _ _ ih => exact congrArg (_ :: ·) ih

theorem Validated.unique {other : List Event} (h : Validated b ks ev)
    (h' : Validated b ks other) : ev = other :=
  Option.some.inj ((validated_iff.mpr h).symm.trans (validated_iff.mpr h'))

end JsProof.Objects.Temporal.FieldOrder
