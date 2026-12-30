import Test262TemporalFractionalDigitsCall

/-!
The nonintegral cases reuse one mutable result. A read after a
successful assignment retrieves the new UTF-16 value in either Script
mode. An assertion of a thrown exception cannot write the binding.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFractionalDigits
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Options (Field Step Decision)
open Objects.Temporal.FractionalDigits (Layout Floor numeric Fixed matchesFixed)
open TemporalInvalid (Realm Site Live Caught)
open TemporalPrecision (Entries Bag Pristine Seen)
open TemporalStringPrecision (Saved site)
open TemporalLex (Reader take word string endTest)

/-- `let string` and reassignment are kept separate from an inline
comparison. No invalid query may initialize the binding. -/
def store (prev : Option Text) (q : Query) : Option (Option Text) :=
  match q.use,prev,q.expected with
  | .direct,_,_ => some prev
  | .declare,none,some v | .update,some _,some v => some (some v)
  | _,_,_ => none

def slot := key "string"

def Declared (strict : Bool) (v : Text) :=
  ∀ global, ∃ (s t : TopLevel.Env),
    (TopLevel.Env.mk global []).declare (.script strict) slot .mutable = some s ∧
    s.read (.script strict) slot = none ∧
    s.initialize slot (TemporalInvalid.text v) = some t ∧
    t.read (.script strict) slot = some (TemporalInvalid.text v) ∧ t.target = global

def Updated (strict : Bool) (old v : Text) :=
  ∀ env : TopLevel.Env, ∃ t : TopLevel.Env,
    (env.push slot ⟨some (TemporalInvalid.text old),true⟩).assign
      (.script strict) slot (TemporalInvalid.text v) = some t ∧
    t.read (.script strict) slot = some (TemporalInvalid.text v) ∧ t.target = env.target

theorem declared (strict : Bool) (v : Text) : Declared strict v := by
  intro global
  let s := (TopLevel.Env.mk global []).push slot ⟨none,true⟩
  let t := s.push slot ⟨some (TemporalInvalid.text v),true⟩
  refine ⟨s,t,rfl,?_,TopLevel.initialize_head _ _ _ _,?_,rfl⟩ <;> rw [TopLevel.read_head]

theorem updated (strict : Bool) (old v : Text) : Updated strict old v := by
  intro env
  let t := (env.push slot ⟨some (TemporalInvalid.text old),true⟩).push slot
    ⟨some (TemporalInvalid.text v),true⟩
  exact ⟨t,TopLevel.assign_head _ _ _ _ _,TopLevel.read_head _ _ _ _,rfl⟩

inductive Stored (strict : Bool) : Option Text → Use → Option Text → Option Text → Prop where
  | inlineValue {v x} : Stored strict v .direct x v
  | letValue {x} : Declared strict x → Stored strict none .declare (some x) (some x)
  | putValue {v x} : Updated strict v x → Stored strict (some v) .update (some x) (some x)

theorem stored {old q next} (ok : store old q = some next) (strict : Bool) :
    Stored strict old q.use q.expected next := by
  obtain ⟨b,x,u⟩ := q
  cases u <;> cases old <;> cases x <;> cases ok
  all_goals first | exact .inlineValue | exact .letValue (declared _ _) | exact .putValue (updated _ _ _)

end JsProof.Test262.TemporalFractionalDigits
