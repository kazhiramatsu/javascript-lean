import FlowAnnexPropertyHeap
import FlowAnnexIterationPull
import FlowClassOrdinarySet
import Test262AnnexPropertyPublish

/-!
Sloppy assignment performs Set on the actual binding object, even
after deletion by the first helper. Search for the descriptor, dispatch
the write with the global receiver, require normal true and project
the changed heap. The caller receives the allocated function identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexPropertyComposition
open Objects Flow.Linear
open AnnexEval (State Home V Form Literal)
open AnnexOverwrite (Flags globalId realm)
open GeneratorMeta (num key str ascii)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {form : Form} {s t u : State} {v : V} {strict undo : Bool} {flags : Flags}


open AnnexProperty (view self Published)
open AnnexEvalComposition (choose choose_eq enter enter_eq)
open DescriptorScripts (Store)

def assignment (v : V) (fuel : Nat) :=
  Flow.OrdinaryAccess.set (AnnexIteration.fire DescriptorScripts.invoke)
    globalId (key "f") v self fuel

theorem assignment_iff {h q : Store} {result : Objects.Completion Bool} {fuel : Nat} :
    Trace (assignment v fuel) h result q ↔
      Objects.Set DescriptorScripts.invoke h globalId (key "f") v self fuel (result,q) :=
  Flow.VM.execution_iff.trans ((Flow.OrdinaryAccess.set_iff
    (AnnexIteration.models DescriptorScripts.invoke) ..).trans Objects.set_iff.symm)

def write (flags : Flags) (v : V) : Code State Unit :=
  .read fun s =>
    (isolate (view s) (assignment v (view s).nodes.length)).bind fun
      | (.normal true,h) => commit h (some (flags.data v))
      | _ => .blocked "global assignment did not succeed"

theorem write_iff :
    Trace (write flags v) s () t ↔
      ∃ h, Objects.Set DescriptorScripts.invoke (view s) globalId (key "f") v self
        (view s).nodes.length (.normal true,h) ∧
        AnnexProperty.Projection s h (some (flags.data v)) t := by
  rw [write,Trace,Flow.VM.execution_iff,Flow.Runs.read_iff,← Flow.VM.execution_iff]
  constructor
  · intro done
    obtain ⟨⟨c,h⟩,m,first,rest⟩ := bind_iff.mp done
    obtain ⟨ran,rfl⟩ := isolate_trace.mp first
    have op := assignment_iff.mp ran
    cases c with
    | normal b =>
      cases b with
      | true => exact ⟨h,op,commit_iff.mp rest⟩
      | false => cases Flow.VM.execution_iff.mp rest
    | _ => cases Flow.VM.execution_iff.mp rest
  · rintro ⟨h,run,project⟩
    exact bind_iff.mpr ⟨(.normal true,h),s,isolate_trace.mpr ⟨assignment_iff.mpr run,rfl⟩,commit_iff.mpr project⟩

def publish (flags : Flags) (form : Form) : Code State V :=
  (choose form.control).bind fun
    | .f => (enter .undef).bind fun f => (write flags f).bind fun _ => .done f
    | .alternate => .blocked "inactive branch"

theorem publish_iff :
    Trace (publish flags form) s v t ↔
      Published flags form s t ∧ (AnnexEval.enter s .undef).localF = v := by
  have selected : effect (choose form.control) s = some (.f,s) := by
    rw [choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  rw [Trace,trace_iff,publish,sequence,selected]
  dsimp only [Bind.bind,Option.bind]
  rw [sequence,enter_eq]
  dsimp only [Bind.bind,Option.bind]
  constructor
  · intro ok
    obtain ⟨_,written,out⟩ := then_iff.mp (trace_iff.mpr ok)
    obtain ⟨value,rfl⟩ := done_iff.mp out
    exact ⟨⟨AnnexEval.selects form,write_iff.mp written⟩,value⟩
  · rintro ⟨done,rfl⟩
    exact trace_iff.mp (then_iff.mpr ⟨_,write_iff.mpr done.written,.refl⟩)

theorem visible (done : Trace (publish flags form) s v t) :
    Trace (AnnexEvalComposition.get .global .f) t v t ∧
      Trace (AnnexEvalComposition.invoke v) t .undef t := by
  obtain ⟨published,rfl⟩ := publish_iff.mp done
  obtain ⟨_,_,read,call⟩ := published.lookup
  rw [Trace,Trace,trace_iff,trace_iff,AnnexEvalComposition.get_eq,
    AnnexEvalComposition.invoke_eq,read,call]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AnnexPropertyComposition
