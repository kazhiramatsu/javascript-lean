import FlowTemporalWithMerge
import FlowTemporalWithMaterialize
import Test262TemporalMerge

/-!
Reject an empty update or missing required fields before creating
a date. Normal trials use the stored overflow options. The abrupt
trials omit the options argument and catch the realm's TypeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMergeComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key str)
open TemporalMerge (Params Calendars At OptionAt put)
open TopLevel (Env)
open TemporalDense
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j id opt : ObjectId} {v z : DateValue} {r : TemporalMerge.Realm}
  {strict reject : Bool} {p : Params} {e f g : Env}
  {target : Object} {fields : Fields} {args : List V} {exp : TemporalMerge.Expected}
open TemporalWith (Plan)
open TemporalMerge (Trial Ready)
variable {ctx : TemporalMerge.Program} {x : Trial} {xs ys : List Trial}
  {name : String}

open TemporalWith (policy_iff change_iff normal_iff fault_iff thrown_iff)

def result (r : TemporalMerge.Realm) (p : Params) (id opt : ObjectId)
    (v : DateValue) : Trial → Plan S
  | .throws fields =>
    before (fun _ _ => TemporalWith.fault p v fields = true) (TemporalWith.thrown r .type)
  | .normal fields wanted =>
    TemporalWith.policy r opt <|
      choose fun z => TemporalWith.change p v fields z (TemporalWith.normal r p id z wanted)

theorem result_iff :
    Pass (result r p id opt v x) w a t b ↔ TemporalMerge.Result r p v id opt w a x t b := by
  constructor
  · intro ran
    cases x with
    | throws =>
      rw [result,before_iff,fault_iff,thrown_iff] at ran
      obtain ⟨bad,caught,rfl⟩ := ran
      exact .throws bad caught
    | normal =>
      rw [result,policy_iff,choose_iff] at ran
      obtain ⟨policy,z,change⟩ := ran
      obtain ⟨ok,answer⟩ := change_iff.mp change
      obtain ⟨j,made,new,diff,slot,read,rfl⟩ := normal_iff.mp answer
      exact .normal policy ok made new diff slot read
  · intro h
    cases h with
    | normal policy ok made new diff slot read =>
      exact policy_iff.mpr ⟨policy,choose_iff.mpr ⟨_,change_iff.mpr ⟨ok,
        normal_iff.mpr ⟨_,made,new,diff,slot,read,rfl⟩⟩⟩⟩
    | throws over caught =>
      exact before_iff.mpr ⟨fault_iff.mpr over,thrown_iff.mpr ⟨caught,rfl⟩⟩

def response (r : TemporalMerge.Realm) (p : Params) (v : DateValue)
    (fields : Fields) (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  if TemporalWith.fault p v fields then
    return (w.push (TemporalInvalid.rangeObject (TemporalTypes.typed r.base r.typeError)) none,a)
  let z ← (TemporalWith.merged p v fields).propose p.system p.kind
  let (_,t,b) ← TemporalWith.create r p z w a
  return (t,b)

theorem response_image (ok : Pass (result r p id opt v x) w a t b) :
    response r p v x.extra w a = some (t,b) := by
  rw [response]
  cases x with
  | throws =>
    obtain ⟨fault,caught⟩ := before_iff.mp ok
    rw [TemporalMerge.Trial.extra,ite_eq_left fault]
    obtain ⟨eq,rfl⟩ := TemporalWith.error_image caught
    rw [eq]
    rfl
  | normal =>
    obtain ⟨_,rest⟩ := policy_iff.mp ok
    obtain ⟨z,change⟩ := choose_iff.mp rest
    obtain ⟨no,proposal⟩ := TemporalWith.change_determined change
    obtain ⟨j,made,_,_,_,_,rfl⟩ := normal_iff.mp (change_iff.mp change).2
    rw [TemporalMerge.Trial.extra,no]
    exact Assign.bind_some_iff.mpr ⟨_,proposal,Assign.bind_some_iff.mpr
      ⟨(j,t,_),Assign.bind_some_iff.mpr ⟨_,made,rfl⟩,rfl⟩⟩

end JsProof.Test262.TemporalMergeComposition
