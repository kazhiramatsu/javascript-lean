import FlowClassStringRawAssignFile
import FlowClassStringDescriptor
import Test262StringRawGetter

/-! Locating the raw descriptor reads only the named receiver. Length and index operations also read raw and operate on the returned object. -/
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

def nestedPlan (root : ObjectId) : Code ObjectId :=
  (methods.base.get root Objects.StringRaw.rawKey).bind fun
  | .normal (.object i) => .done i
  | _ => .blocked "raw did not supply an object"

theorem nested_iff {root h i t} : Runs machine (nestedPlan root) h i t ↔
    Get getter h root Objects.StringRaw.rawKey (.object root) h.nodes.length
      (.normal (.object i),t) := by
  rw [nestedPlan,Runs.bind_iff]
  constructor
  · rintro ⟨result,u,read,out⟩
    cases result with
    | normal v =>
      cases v <;> cases out
      exact StringRaw.read_iff.mp ((models.base.get ..).mp read)
    | _ => cases out
  intro got
  exact ⟨.normal (.object i),t,(models.base.get ..).mpr (StringRaw.read_iff.mpr got),.done⟩

def targetPlan (name : String) (site : Site) : Code ObjectId :=
  (location name).bind fun root =>
    match site with
    | .raw => .done root
    | _ => nestedPlan root

theorem target_iff {name site h i t} :
    Runs machine (targetPlan name site) h i t ↔ Target h name site i t := by
  rw [targetPlan,Runs.bind_iff]
  constructor
  · rintro ⟨root,s,base,next⟩
    obtain ⟨read,rfl⟩ := location_iff.mp base
    cases site with
    | raw => cases next; exact .root read
    | length | index => exact .inner read (by intro no;cases no) (nested_iff.mp next)
  intro target
  cases target with
  | root read => exact ⟨_,_,location_iff.mpr ⟨read,rfl⟩,.done⟩
  | inner read inside got =>
    refine ⟨_,_,location_iff.mpr ⟨read,rfl⟩,?_⟩
    cases site with
    | raw => exact False.elim (inside rfl)
    | _ => exact nested_iff.mpr got

end JsProof.Test262.StringRawGetter.GetterFlow
