import Test262TemporalDefaultObserve

/-!
Pure computation after binding lookup. A duration supplied as a
record must pass the same ordered numeric conversion and sign
checks as the direct constructor. The result does not consult an
assertion. Its validity and family are checked before allocation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDefault
open Objects Objects.Temporal Objects.Temporal.Constrain
open TemporalInvalid (Realm Site Ready Live Fixture Op)
open TemporalTypes (Part Stored Clean)
open TemporalConstruct (Input Literal)
open Values (Number Text)

def Amount.value (sub : Bool) : Amount → Option Duration
  | .instanceOf x => do
    let .duration d ← x.evaluate | none
    guard (!sub || (TemporalTypes.negateDuration d).valid)
    return d
  | .record xs =>
    if TemporalTypes.validDuration xs sub then some (TemporalTypes.duration xs) else none

def select : Option Parts → Option Parts → Option Parts
  | some xs,none | none,some xs => some xs
  | _,_ => none

def compute (localFields : Option Parts) : Source → Option Payload
  | .factory f xs => do
    guard localFields.isNone
    fields f false xs initial
  | .update x bound => do
    let args ← select bound localFields
    let v ← x.input.evaluate
    let a ← toCivil v
    fields x.input.family true args a
  | .change x sub amt => do
    guard localFields.isNone
    let v ← x.input.evaluate
    let d ← amt.value sub
    move v sub d

inductive Material (sub : Bool) : Amount → Duration → Prop where
  | instanceOf {x : Input} {d} : x.evaluate = some (.duration d) →
      (sub = true → (TemporalTypes.negateDuration d).valid = true) →
      Material sub (.instanceOf x) d
  | record {xs} : TemporalTypes.validDuration xs sub = true →
      Material sub (.record xs) (TemporalTypes.duration xs)

theorem material {sub amt d} (hit : Amount.value sub amt = some d) : Material sub amt d := by
  cases amt with
  | instanceOf x =>
    obtain ⟨v,got,ok⟩ := Assign.bind_some_iff.mp hit
    cases v <;> try cases ok
    obtain ⟨_,valid,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    unfold guard at valid
    split at valid
    · rename_i h
      refine .instanceOf got (fun yes => ?_)
      rw [yes] at h
      exact h
    · cases valid
  | record xs =>
    rw [Amount.value] at hit
    split at hit <;> cases hit
    exact .record (by assumption)

inductive Computed (out : Payload) : Option Parts → Source → Prop where
  | factory {f xs} : Regulated f false xs initial out → Computed out none (.factory f xs)
  | update {x : Fixture} {arg bound xs v a} : select bound arg = some xs →
      x.input.evaluate = some v → toCivil v = some a →
      Regulated x.input.family true xs a out → Computed out arg (.update x bound)
  | change {x : Fixture} {v sub amt d} : x.input.evaluate = some v → Material sub amt d →
      Moved v sub d out → Computed out none (.change x sub amt)

theorem computed {arg src out} (hit : compute arg src = some out) :
    Computed out arg src := by
  cases src with
  | factory f xs =>
    cases arg with
    | none => exact .factory (regulated hit)
    | some => cases hit
  | update x b =>
    obtain ⟨args,used,h⟩ := Assign.bind_some_iff.mp hit
    obtain ⟨v,got,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨a,time,h⟩ := Assign.bind_some_iff.mp h
    exact .update used got time (regulated h)
  | change x sub d =>
    cases arg with
    | some => cases hit
    | none =>
      rw [compute] at hit
      obtain ⟨_,_,h⟩ := Assign.bind_some_iff.mp hit
      obtain ⟨v,got,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨amt,duration,h⟩ := Assign.bind_some_iff.mp h
      exact .change got (material duration) (moved h)

theorem Computed.valid {arg src out} (h : Computed out arg src) :
    out.family = src.site.family ∧ out.valid = true := by
  cases h with
  | factory made => exact ⟨made.result.family,made.result.valid⟩
  | update _ _ _ made => exact ⟨made.result.family,made.result.valid⟩
  | change hit _ moved =>
    obtain ⟨_,_,_,_,_,_,result⟩ := moved.changed
    exact ⟨result.family.trans (TemporalConstruct.valid hit).2.2.1,result.valid⟩

end JsProof.Test262.TemporalDefault
