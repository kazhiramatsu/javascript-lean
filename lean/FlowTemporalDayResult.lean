import FlowTemporalWithConstrain
import FlowTemporalWithMaterialize
import Test262TemporalDayFragments

/-!
Execute both outcomes of a .with update. Only an explicit rejecting
option can take the RangeError branch. Otherwise resolve and create the
new date and run the field checks from the day helper.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDayComposition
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
open TemporalDay (Dates Statement Trial Extension)
variable {d : Dates} {ctx : TemporalDay.Program} {x : Trial} {xs ys : List Statement}
  {name : String}

open TemporalWith (constrain constrain_iff overflow overflow_iff thrown thrown_iff normal normal_iff)

def result (r : TemporalMerge.Realm) (p : Params) (id : ObjectId) (v : DateValue) (x : Trial) :
    Plan S :=
  match x.expect with
  | some wanted => choose fun z => constrain p v x.edit x.reject z (normal r p id z wanted)
  | none => if x.reject then overflow p v x.edit (thrown r .range) else abort

theorem result_iff :
    Pass (result r p id v x) w a t b ↔ TemporalDay.Result r p v id w a x t b := by
  constructor
  · intro ran
    obtain ⟨edit,reject,expected⟩ := x
    cases expected with
    | some wanted =>
      obtain ⟨z,change⟩ := choose_iff.mp ran
      obtain ⟨ok,answer⟩ := constrain_iff.mp change
      obtain ⟨j,made,new,diff,slot,read,rfl⟩ := normal_iff.mp answer
      exact .normal ok made new diff slot read
    | none =>
      cases reject with
      | false => exact False.elim (abort_iff.mp ran)
      | true =>
        obtain ⟨over,bad⟩ := overflow_iff.mp ran
        obtain ⟨caught,rfl⟩ := thrown_iff.mp bad
        exact .throws over caught
  · intro h
    cases h with
    | normal ok made new diff slot read =>
      exact choose_iff.mpr ⟨_,constrain_iff.mpr ⟨ok,
        normal_iff.mpr ⟨_,made,new,diff,slot,read,rfl⟩⟩⟩
    | throws over caught => exact overflow_iff.mpr ⟨over,thrown_iff.mpr ⟨caught,rfl⟩⟩

def response (r : TemporalMerge.Realm) (p : Params) (v : DateValue) (x : Trial)
    (w : World S) (a : Calendars) : Option (World S × Calendars) := do
  match ← TemporalWith.answer p v x.edit x.reject with
  | .rangeError => return (w.push (TemporalInvalid.rangeObject r.base) none,a)
  | .normal z =>
    let (_,t,b) ← TemporalWith.create r p z w a
    return (t,b)

theorem response_image (ok : Pass (result r p id v x) w a t b) :
    response r p v x w a = some (t,b) := by
  cases result_iff.mp ok with
  | @normal edit reject z exp j t answer invoke _ _ _ _ =>
    exact Assign.bind_some_iff.mpr ⟨_,TemporalWith.determined answer,
      Assign.bind_some_iff.mpr ⟨(j,t,_),Assign.bind_some_iff.mpr ⟨_,invoke,rfl⟩,rfl⟩⟩
  | throws answer caught =>
    obtain ⟨_,raised,_⟩ := caught
    obtain eq := (Prod.mk.inj raised).2
    exact Assign.bind_some_iff.mpr ⟨_,TemporalWith.determined answer,by rw [← eq];rfl⟩

end JsProof.Test262.TemporalDayComposition
