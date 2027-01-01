import FlowTypedCallbackRun
import FlowIndependent
import FlowTypedCallbackInit
import Test262TypedCallback

/-! A fresh frame log and output column for each syntactic call.
The common input image is retained across the ordered call list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackComposition
open TypedCallback
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Prepared)
open GeneratorMeta (V)
open Objects.ArrayCallback (Trail)
open Flow.Linear (Code effect sequence ask ask_eq fetch insist continue_eq)
open Flow.Linear.Query (eval)
open Flow.Callback.Typed (walk Trace)
variable {p : TypedCallback.Program} {mode little half : Bool} {c : Call} {k : Element}
  {f : Factory} {mem : Objects.DataViews.Bytes} {out : Trail Log}
  {dest : TypedCallback.Target}

def Calls (p : TypedCallback.Program) (mode : Bool) (k : Element) (f : Factory) (le : Bool)
    (bytes : Objects.DataViews.Bytes) :=
  Flow.Independent.Trace (runner mode).expand ⟨initial,[]⟩
    (fun c => dispatch p mode c k f le bytes)
    (fun c result _ => Inherited (p.sample.request.layout k f) c.method ∧ result.2.Real k le)
    p.calls

theorem calls_iff :
    Calls p mode k f little mem ↔ ∀ c ∈ p.calls, Run p mode c k f little mem := by
  rw [Calls,Flow.Independent.trace_iff]
  constructor
  · intro all c seen
    obtain ⟨⟨result,dest⟩,⟨h,log⟩,ran,found,real⟩ := all c seen
    refine ⟨found,⟨result,h,log.reverse⟩,dest,?_,real⟩
    dsimp only [Checked]
    rw [List.reverse_reverse]
    exact ran
  · intro all c seen
    obtain ⟨found,out,dest,checked,real⟩ := all c seen
    exact ⟨(out.result,dest),_,checked,found,real⟩

def Visit (p : TypedCallback.Program) (mode little : Bool) (f : Factory) (k : Element) :=
  ∃ bytes, TypedFill.Initialized p.sample k f little bytes ∧
    Species (p.sample.request.layout k f) (.live (p.sample.request.capacity k)) ∧
    Calls p mode k f little bytes

theorem visit_iff : Visit p mode little f k ↔ TypedCallback.Visit p mode little f k := by
  constructor
  · rintro ⟨bytes,ready,ctor,all⟩
    have source := TypedFill.initialized_iff.mp ready
    exact ⟨bytes,source,ctor,fun c seen => (run_iff source).mp (calls_iff.mp all c seen)⟩
  · rintro ⟨bytes,ready,ctor,all⟩
    exact ⟨bytes,TypedFill.initialized_iff.mpr ready,ctor,calls_iff.mpr fun c seen => (run_iff ready).mpr (all c seen)⟩

end JsProof.Test262.TypedCallbackComposition
