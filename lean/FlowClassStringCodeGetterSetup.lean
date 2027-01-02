import FlowClassStringDescriptor
import FlowClassStringRawFile
import FlowClassStringCodesFile
import Test262StringCodeGetter

/-! Prepare a separate declaration, resolve defineProperty, then install a fresh throwing accessor. Stability of the same descriptor is checked before and after the calls. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodeGetter.GetterFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State getter proto user)
open StringScripts.StringFlow (Code V fire fires allocate)
open PrimitiveHome (key)
open Values (Text)
open StringRegExp.DescriptorFlow (attributesPlan attributes_effect defineAt define_iff)
open StringCodes.CodesFlow (reference reference_iff)

open StringRaw.RawFlow (store store_iff)

def declare (name : String) : Code Unit :=
  (allocate (proto 0)).bind fun i => (store name (.object i)).bind fun _ =>
    (reference 34 (key "Object") 40).bind fun _ =>
      (reference 40 (key "defineProperty") 41).bind fun _ =>
      .read fun t => expectTrue (decide (t.extra.read name = some (.object target)))

theorem declared_run (name) : Runs machine (declare name) initial () (declared name) := by
  obtain ⟨read,_,_,object,method,_⟩ := bound name
  exact Flow.Linear.joined.mpr
    ⟨target,(initial.allocate (proto 0)).2,rfl,Runs.bind_iff.mpr
      ⟨_,declared name,store_iff.mpr rfl,Runs.bind_iff.mpr ⟨_,_,reference_iff.mpr object,
        Runs.bind_iff.mpr ⟨_,_,reference_iff.mpr method,
          Runs.read_iff.mpr ((Confirms.test ..).run.mpr ⟨decide_eq_true read,rfl⟩)⟩⟩⟩⟩

def install (name : String) (k : Text) : Code Unit :=
  (declare name).bind fun _ =>
    (attributesPlan .throwing).bind fun attr => defineAt target (.string k) attr

theorem install_iff {name k t} :
    Runs machine (install name k) initial () t ↔ Defined name k t := by
  rw [install,Flow.Linear.runs_iff,sequence,Flow.Linear.runs_iff.mp (declared_run name)]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,attributes_effect]
  change effect (defineAt target (.string k) (descriptor name).1) (descriptor name).2 = _
    ↔ Defined name k t
  rw [← Flow.Linear.runs_iff,define_iff]
  constructor
  · exact defined
  intro ok
  obtain ⟨_,_,d,before,after,desc,valid,hit,changed,node,eq,_⟩ := ok
  exact define_iff.mp (StringRegExp.DescriptorFlow.installed_iff.mpr
    ⟨d,_,before,after,desc,valid,hit,changed,node,eq⟩)

def witness (k : Text) : Code Unit :=
  .read fun h => expectTrue (present h k)

theorem witness_iff {h t k} :
    Runs machine (witness k) h () t ↔ Present h k ∧ t = h := by
  rw [witness,Runs.read_iff,(Confirms.test ..).run]
  constructor
  · exact fun hit => ⟨found hit.1,hit.2⟩
  rintro ⟨⟨⟨o,slot,own⟩,_,body,_⟩,rfl⟩
  refine ⟨?_,rfl⟩
  rw [present,slot,Option.bind_some,own,body]
  rfl

end JsProof.Test262.StringCodeGetter.GetterFlow
