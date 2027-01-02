import JModelAsyncMachine
import JModelPipeline
import Test262TypedPredicateDetach
import FlowTypedCallbackDetach

/-!
Use the predicate-specific method reader, keeping the original helper
order. Record the exact invocation count and inspect every issued callback
on the VM, including reads after its initial detachment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedPredicateJournal
open Test262 Objects Objects.ArrayCallback
open TypedCallbackChange (Journal Memory Factories selected arguments)
open TypedCallbackChangeComposition (Loop Physical body report)
open TypedArrayFamily (Factory)
open Objects.TypedArrays (Element)
open AsyncMachine (Ends)
variable {p : TypedPredicateDetach.Program} {k : Element} {f : Factory} {le : Bool}

def Audit (p : TypedPredicateDetach.Program) (out : Trail Journal) :=
  p.count = out.heap.extra.calls ∧
  ∀ e ∈ out.events, ∀ call, e.call = some call →
    ∃ h t : Memory, ∃ value i, arguments p.method call.args = some (value,i) ∧
      Ends (body p.task call) h (.normal (.primitive p.result)) t ∧
      ((h.extra.calls = 0 ∧ t.extra.steps = h.extra.steps ++ [.read i value,.detach]) ∨
       (h.extra.calls ≠ 0 ∧ value = .undef ∧ t.extra.steps = h.extra.steps ++ [.read i value]))

def Observed (p : TypedPredicateDetach.Program) (k : Element) (f : Factory) (le : Bool) :=
  ∃ bytes out dest,
    TypedFill.Initialized p.task.sample k f le bytes ∧ Loop p.task out ∧
    Physical p.task out (p.task.sample.snapshot k f le bytes) ∧
    Ends (report p.task out) () dest () ∧ TypedCallbackComposition.Sink k le dest ∧ Audit p out

theorem observed_iff :
    Observed p k f le ↔ TypedCallbackChangeComposition.Visit p.task k f le := by
  constructor
  · rintro ⟨bytes,out,dest,start,loop,physical,seen,sink,_⟩
    exact ⟨bytes,out,dest,start,loop,physical,seen,sink⟩
  · rintro ⟨bytes,out,dest,start,loop,physical,seen,sink⟩
    have report := TypedCallbackChangeComposition.report_iff.mp seen
    exact ⟨bytes,out,dest,start,loop,physical,seen,sink,report.2.2,
      fun _ hit _ posted => TypedCallbackDetachComposition.invocation (p := p) loop hit posted⟩

def Evidence (p : TypedPredicateDetach.Program) :=
  ∀ flags half le, Factories (fun f k => Observed p k (selected p.task f) le)
    (p.family.elements half) (TypedArraySetup.factories .mutable flags)

theorem evidence_iff : Evidence p ↔ TypedPredicateDetach.Passed p := by
  change _ ↔ TypedCallbackDetach.Passed p
  rw [← TypedCallbackDetachComposition.passed_iff]
  constructor
  · intro checked flags half le
    exact (TypedCallbackChangeComposition.factories_iff fun _ _ => observed_iff).mp
      (checked flags half le)
  · intro checked flags half le
    exact (TypedCallbackChangeComposition.factories_iff fun _ _ => observed_iff).mpr
      (checked flags half le)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} :
    TypedPredicateDetach.Pass strict src ↔ Accepted sys s TypedPredicateDetach.lexAll
      TypedPredicateDetach.parse strict src Evidence := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mpr h⟩,
    fun ⟨ts,p,l,r,h⟩ => ⟨ts,p,l,r,evidence_iff.mp h⟩⟩

end JsProof.JSCert.Registered.TypedPredicateJournal
