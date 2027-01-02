import FlowGlobalLayerSnapshot

/-!
Feed the freshly allocated descriptor back to the caller through
the second binding and return its actual heap. The first binding
remains undefined when descriptor inspection has finished.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalLayerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Heap)
open Objects.TopLevel (Env find)
open Directive (key number)
open GlobalLayer (V Body room pending installed entry beforeA afterA beforeB afterB beforeC finish a b c)
variable {e t u : Env} {k : Key} {v : V} {w strict nested : Bool} {mode : Option Bool}
  {act : Body} {p : Script} {h g : Store}

open GlobalLayer (initial realm arrayKey other arrayHeap EachRead arrayDescriptor)
variable {j : ObjectId}

def holders (strict : Bool) : Code Env Unit :=
  (reserve strict arrayKey true).bind fun _ =>
    (reserve strict other true).bind fun _ =>
      (fill arrayKey .undef).bind fun _ =>
        (load strict arrayKey).bind fun v => require (v = .undef) (.done ())

def before := installed (pending (pending realm arrayKey true) other true) arrayKey true .undef
def after (j : ObjectId) := installed before other true (.object j)

theorem prepared (strict) : store (holders strict) realm = some before := by
  obtain ⟨first,second,init,see,_⟩ := GlobalLayer.arrayShadow strict
  rw [holders,store_prefix ((reserve_eq ..).trans first),store_prefix ((reserve_eq ..).trans second),
    store_prefix ((fill_eq ..).trans init),store_continue (load_eq see),require,ite_eq_left rfl];rfl

def publish (strict : Bool) (j : ObjectId) (h : Store) : Code Env Store :=
  (fill other (.object j)).bind fun _ =>
    (load strict other).bind fun
    | .object i => (isolate h (fields i)).bind fun pair => .done pair.2
    | _ => .blocked "expected a descriptor"

def shadow (strict : Bool) : Code Env Store :=
  (holders strict).bind fun _ => .read fun e =>
    (isolate (initial e.target) (inspect strict)).bind fun result =>
      publish strict result.1 result.2

theorem shadow_ok (strict : Bool) :
    ∃ j h, Trace (shadow strict) realm h (after j) ∧
      IntrinsicOwn.Fresh arrayHeap h 0 j arrayDescriptor ∧ EachRead h j ∧
      Trace (load strict arrayKey) (after j) .undef (after j) := by
  obtain ⟨_,_,_,_,_,_,fn,lookup,j,h,desc,fresh,saved,read,still,checks⟩ := GlobalLayer.arrayShadow strict
  refine ⟨j,h,then_iff.mpr ⟨_,store_trace.mpr (prepared strict),?_⟩,
    fresh,checks,trace_iff.mpr (load_eq still)⟩
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,←Flow.VM.execution_iff]
  have ran := inspect_ok strict fn lookup desc
  refine bind_iff.mpr ⟨(j,h),before,isolate_trace.mpr ⟨ran,rfl⟩,?_⟩
  refine then_iff.mpr ⟨after j,update_trace.mpr saved,bind_iff.mpr
    ⟨_,_,trace_iff.mpr (load_eq read),?_⟩⟩
  exact bind_iff.mpr ⟨((),h),_,isolate_trace.mpr ⟨store_trace.mpr (fields_ok checks),rfl⟩,
    done_iff.mpr ⟨rfl,rfl⟩⟩

end JsProof.Test262.GlobalLayerComposition
