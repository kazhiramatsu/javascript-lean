import FlowClassStringRawGetterObserve
import FlowClassStringCodeAliasCapture

/-! Deleting an accessor leaves an own-property gap. Resolve the reference again in that heap before assigning the repair text. An inherited setter or another target is never silently replaced by a data write. -/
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

open StringCodeAlias.AliasFlow (erase erase_iff)

def repair (name : String) (s : Site) (v : Text) : Code Unit :=
  (targetPlan name s).bind fun i => (erase i s.key).bind fun _ =>
  (targetPlan name s).bind fun j =>
  (Flow.OrdinaryAccess.set fire j s.key (.primitive (.text v)) (.object j) 3).bind fun result =>
    expectTrue (decide (result = .normal true))

theorem repair_iff {name s v h t} :
    Runs machine (repair name s v) h () t ↔ Replaced h name s v t := by
  rw [repair,Runs.bind_iff]
  constructor
  · rintro ⟨i,a,read,next⟩
    obtain ⟨_,b,erase,rest⟩ := Runs.bind_iff.mp next
    obtain ⟨j,c,readAgain,store⟩ := Runs.bind_iff.mp rest
    obtain ⟨result,u,set,check⟩ := Runs.bind_iff.mp store
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true eq
    have removed := erase_iff.mp erase
    obtain ⟨_,o,_,node,gone,_⟩ := removed.gone
    exact ⟨i,a,b,j,c,target_iff.mp read,removed,⟨o,node,gone⟩,target_iff.mp readAgain,
      Objects.set_iff.mpr ((Flow.OrdinaryAccess.set_iff fires ..).mp set)⟩
  rintro ⟨i,a,b,j,c,read,erase,_,readAgain,wrote⟩
  exact ⟨i,a,target_iff.mpr read,Runs.bind_iff.mpr
    ⟨_,b,erase_iff.mpr erase,Runs.bind_iff.mpr ⟨j,c,target_iff.mpr readAgain,
      Runs.bind_iff.mpr ⟨_,_,(Flow.OrdinaryAccess.set_iff fires ..).mpr
        (Objects.set_iff.mp wrote),(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩⟩⟩⟩

def command (name : String) : Step → Code Unit
  | .observe s want => (setup name s).bind fun r => assertion name r s want
  | .replace s v => repair name s v

theorem command_iff {name step h t} :
    Runs machine (command name step) h () t ↔ Stepped h name step t := by
  constructor
  · intro run
    cases step with
    | observe site want =>
      obtain ⟨r,_,init,body⟩ := Runs.bind_iff.mp run
      obtain ⟨ok,rfl⟩ := setup_iff.mp init
      exact .observe ok (assertion_iff.mp body)
    | replace => exact .replace (repair_iff.mp run)
  intro accepted
  cases accepted with
  | observe ok body => exact Runs.bind_iff.mpr ⟨_,_,setup_iff.mpr ⟨ok,rfl⟩,assertion_iff.mpr body⟩
  | replace valid => exact repair_iff.mpr valid

end JsProof.Test262.StringRawGetter.GetterFlow
