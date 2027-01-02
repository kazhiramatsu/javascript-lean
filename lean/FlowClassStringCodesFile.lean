import FlowClassStringCodesWalk
import Test262StringCodes

/-! Read both the global String binding and the requested method before evaluating its arguments. All assertions use the actual post-conversion heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCodes.CodesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto getter)
open StringScripts.StringFlow (Code V get get_effect harness)
open StringCalls.ArgumentFlow (input input_effect args_effect)
open PrimitiveHome (key)
open Values (Text)

def resolve (m : Method) : Code Unit :=
  (reference 34 (key "String") 35).bind fun _ => reference 35 (key m.name) m.id

theorem resolve_iff {m h t} : Runs machine (resolve m) h () t ↔ Selected h m t := by
  rw [resolve,Runs.bind_iff]
  exact ⟨fun ⟨_,_,a,b⟩ => ⟨listed m,_,reference_iff.mp a,reference_iff.mp b⟩,
    fun ⟨_,_,a,b⟩ => ⟨_,_,reference_iff.mpr a,reference_iff.mpr b⟩⟩

def call (c : Call) : Code Result :=
  (resolve c.method).bind fun _ => applyMethod c

theorem call_iff {c h out t} :
    Runs machine (call c) h out t ↔ Invoked h c (out,t) := by
  rw [call,Runs.bind_iff]
  exact ⟨fun ⟨_,_,found,called⟩ => ⟨_,resolve_iff.mp found,apply_iff.mp called⟩,
    fun ⟨_,found,called⟩ => ⟨_,_,resolve_iff.mpr found,apply_iff.mpr called⟩⟩

def command (pair : Call × Expected) : Code Unit :=
  (call pair.1).bind fun r => inspect r pair.2

theorem program_iff {h xs t} : Runs machine (Flow.Series.compile command xs) h () t ↔
    Ran h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons pair xs ih =>
    obtain ⟨c,expected⟩ := pair
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨_,_,actual,seen⟩ := Runs.bind_iff.mp one
      obtain ⟨ready,rfl⟩ := inspect_iff.mp seen
      exact .step (call_iff.mp actual) ready (ih.mp tail)
    intro all
    cases all with
    | step called observed rest => exact ⟨_,Runs.bind_iff.mpr
        ⟨_,_,call_iff.mpr called,inspect_iff.mpr ⟨observed,rfl⟩⟩,ih.mpr rest⟩

def Complete (p : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile command p) initial) (Flow.VM.start (.done ()) t)

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨t,exec⟩ => ⟨t,program_iff.mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨t,runs⟩ => ⟨t,Flow.VM.execution_iff.mpr (program_iff.mpr runs)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCodes.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCodes.CodesFlow
