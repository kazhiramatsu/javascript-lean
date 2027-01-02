import JModelArrayCaptureArguments

/-! The same count indexes the logged call, and the logged receiver
identifies the object whose prototype and saved binding are checked.
A constructor returning a separate array must expose a distinct result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SpeciesCaptureVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesCaptures (Realm V Entry slots Operation)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
open Test262.SpeciesScripts (initial)
variable {p : SpeciesCaptures.Program} {plan : SpeciesCaptures.Plan}
  {h t u : Realm} {n fn self : Nat}

open Test262.SpeciesCaptures (Recorded history saved_iff unique_iff uniqueCall)
open Test262.SpeciesScripts (objectNamed)
open SpeciesPropertyVM (prototype prototype_read)

theorem prototype_iff {proto : ObjectId} :
    Runs machine (prototype fn) h proto t ↔
    SpeciesProperties.objectPrototype h fn = some proto ∧ h = t := by
  rw [Flow.Linear.runs_iff,prototype_read]
  cases SpeciesProperties.objectPrototype h fn with
  | none => exact ⟨fun x => (by cases x),fun x => by cases x.1⟩
  | some i => exact ⟨fun x => by cases x;exact ⟨rfl,rfl⟩,
      fun ⟨yes,rfl⟩ => by cases yes;rfl⟩

def receipt (p : SpeciesCaptures.Program) (n : Nat) : Code ObjectId :=
  (pick fun h => objectNamed h p.fn).bind fun fn =>
    .read fun h => require ((SpeciesScripts.kind h fn).constructible = true) <|
      (pick fun t => uniqueCall t fn n).bind fun self =>
      (prototype fn).bind fun proto =>
      (pick fun t => t.node self).bind fun o =>
      require (o.prototype = some proto) <|
        (insist fun t => SpeciesCaptures.saved p.code t self).bind fun _ => .done self

theorem recorded : Runs machine (receipt p n) h self t ↔ Recorded p h n self ∧ h = t := by
  rw [receipt,Runs.bind_iff]
  constructor
  · rintro ⟨fn,a,name,rest⟩
    obtain ⟨found,rfl⟩ := pick_iff.mp name
    rw [Runs.read_iff,require_iff,Runs.bind_iff] at rest
    obtain ⟨kind,i,b,row,rest⟩ := rest
    obtain ⟨unique,rfl⟩ := pick_iff.mp row
    obtain ⟨proto,c,base,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨seen,rfl⟩ := prototype_iff.mp base
    obtain ⟨o,d,obj,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨live,rfl⟩ := pick_iff.mp obj
    rw [require_iff,Runs.bind_iff] at rest
    obtain ⟨protoEq,_,e,globals,done⟩ := rest
    obtain ⟨saved,rfl⟩ := insist_iff.mp globals
    cases done
    exact ⟨⟨fn,proto,o,found,SpeciesEdits.slot_iff.mp kind,unique_iff.mp unique,seen,live,protoEq,
      saved_iff.mp saved⟩,rfl⟩
  · rintro ⟨⟨fn,proto,o,found,kind,unique,seen,live,protoEq,saved⟩,rfl⟩
    refine ⟨fn,h,pick_iff.mpr ⟨found,rfl⟩,?_⟩
    rw [Runs.read_iff,require_iff,Runs.bind_iff]
    refine ⟨SpeciesEdits.slot_iff.mpr kind,self,h,pick_iff.mpr ⟨unique_iff.mpr unique,rfl⟩,
      Runs.bind_iff.mpr ⟨proto,h,prototype_iff.mpr ⟨seen,rfl⟩,
        Runs.bind_iff.mpr ⟨o,h,pick_iff.mpr ⟨live,rfl⟩,?_⟩⟩⟩
    exact require_iff.mpr ⟨protoEq,Runs.bind_iff.mpr
      ⟨(),h,insist_iff.mpr ⟨saved_iff.mpr saved,rfl⟩,.done⟩⟩

end JsProof.JSCert.Registered.SpeciesCaptureVM
