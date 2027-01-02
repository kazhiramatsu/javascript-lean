import FlowClassOrdinaryRead
import FlowAnnexIterationPull
import FlowTryLoopPath
import FlowLinearIsolate
import Test262TryCompletion

/-!
The temporary array is allocated in its own heap. The first reference
reads undefined, and the second raises the TypeError that enters catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCompletionComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow protect)
open Values (Datum)
open GeneratorMeta (V)
open TryCompletion (Attempt Transfer Probe base xKey hooks)
abbrev World := TryCompletion.State
abbrev Script := TryCompletion.Script
variable {s t : World} {q : Probe} {r : TryFlow.Result V}

open Objects.Compound.Property (Location)

def project (v : V) :=
  Flow.OrdinaryReference.read hooks (AnnexIteration.fire hooks.calls)
    (Flow.FieldSchedule.key hooks) (v,xKey)

theorem project_eq (v : V) (h : Objects.Heap Unit) :
    effect (project v) h = TryCompletion.read h v :=
  implementation_eq (Flow.OrdinaryReference.read_iff (ops := hooks)
    (AnnexIteration.models hooks.calls) (Flow.FieldSchedule.key_iff hooks) (v,xKey)) h

def twice : Code (Objects.Heap Unit) (Objects.Completion (Location × V)) :=
  fetch (Objects.Arrays.literal (some 1) []) fun obj =>
    .read fun h =>
      let (i,t) := h.allocate obj
      .write t ((project (.object i)).bind fun
        | .normal (_,v) => project v
        | _ => .blocked "the first read must return a value")

theorem twice_reads :
    Trace (project (.object 2)) TryCompletion.h
      (.normal ((.object 2,.string (GeneratorMeta.ascii "x")),.undef)) TryCompletion.h ∧
    Trace (project .undef) TryCompletion.h .typeError TryCompletion.h ∧
    Trace twice base .typeError TryCompletion.h := by
  obtain ⟨array,one,two,_⟩ := TryCompletion.fails
  have first := Objects.Compound.Property.read_iff.mpr one
  have second := Objects.Compound.Property.read_iff.mpr two
  refine ⟨trace_iff.mpr ((project_eq ..).trans first),
    trace_iff.mpr ((project_eq ..).trans second),?_⟩
  rw [Trace,trace_iff,twice,array]
  change effect ((project (.object 2)).bind _) TryCompletion.h = _
  rw [sequence,project_eq]
  change (TryCompletion.read TryCompletion.h (.object 2) >>= _) = _
  have fst : TryCompletion.read TryCompletion.h (.object 2) = _ := first
  rw [fst]
  exact (project_eq ..).trans second

def attempt : TryCompletion.Attempt → Block World V
  | .data v => .done (.normal (some (.primitive v)))
  | .invalidAccess => (isolate base twice).bind fun
    | (.typeError,_) => .done (.thrown (.object 3))
    | _ => .blocked "the second read must fail"

theorem attempt_eq (a : TryCompletion.Attempt) : Implements (attempt a) (TryCompletion.attempt a) := by
  intro s
  cases a with
  | data => rfl
  | invalidAccess =>
    rw [attempt,sequence,isolate_eq,trace_iff.mp twice_reads.2.2,
      TryCompletion.attempt,TryCompletion.fails.2.2.2]
    rfl

end JsProof.Test262.TryCompletionComposition
