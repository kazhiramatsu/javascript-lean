import FlowClassStringRawGetterTarget
import FlowClassStringRawPrefix

/-! Stop at the exact raw, length or indexed lookup. The index must be within both the length snapshot and the call budget. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringRawGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto user raiseError)
open StringScripts.StringFlow (Code V fire fires allocate)
open StringRaw.RawFlow (methods models resolve resolve_iff)
open StringCodes.CodesFlow (reference reference_iff)
open StringRawAssign.AssignFlow (location location_iff)
open StringRegExp.DescriptorFlow (attributesPlan attributes_effect defineAt define_iff installed_iff)
open PrimitiveHome (key)
open Values (Text)

open Flow.RawSchedule (prepare prepare_iff before before_iff)

def reachPlan (root owner : ObjectId) : Site → Code Unit
  | .raw => expectTrue (decide (root = owner))
  | .length => (nestedPlan root).bind fun i => expectTrue (decide (i = owner))
  | .index k =>
    (prepare methods (.object root)).bind fun
    | .normal p =>
      (expectTrue (decide (p.source = owner ∧ k < p.count ∧ k < 64))).bind fun _ =>
        before methods owner 0 [] k
    | _ => .blocked "reading raw or length failed"

theorem reach_iff {root owner site h u} :
    Runs machine (reachPlan root owner site) h () u ↔ Reached h root owner site u := by
  constructor
  · intro run
    cases site with
    | raw =>
      obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp run
      cases of_decide_eq_true same
      exact .raw
    | length =>
      obtain ⟨_,_,read,test⟩ := Runs.bind_iff.mp run
      obtain ⟨same,rfl⟩ := (Confirms.test ..).run.mp test
      cases of_decide_eq_true same
      exact .length (nested_iff.mp read)
    | index k =>
      obtain ⟨status,t,read,next⟩ := Runs.bind_iff.mp run
      cases status with
      | normal p =>
        obtain ⟨_,_,guarded,prior⟩ := Runs.bind_iff.mp next
        obtain ⟨bounds,rfl⟩ := (Confirms.test ..).run.mp guarded
        obtain ⟨rfl,inside,room⟩ := of_decide_eq_true bounds
        exact .index (Objects.StringRaw.prepare_iff.mp ((prepare_iff models _).mp read))
          inside room ((before_iff models).mp prior)
      | _ => cases next
  intro reached
  cases reached with
  | raw => exact (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩
  | length got => exact Runs.bind_iff.mpr ⟨_,_,nested_iff.mpr got,
      (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩
  | index ready inside room prior =>
    exact Runs.bind_iff.mpr ⟨_,_,(prepare_iff models _).mpr (Objects.StringRaw.prepare_iff.mpr ready),
      Runs.bind_iff.mpr ⟨_,_,(Confirms.test ..).run.mpr ⟨decide_eq_true ⟨rfl,inside,room⟩,rfl⟩,
        (before_iff models).mpr prior⟩⟩

end JsProof.Test262.StringRawGetter.GetterFlow
