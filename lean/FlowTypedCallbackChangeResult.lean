import FlowTypedCallbackChangePhysical
import FlowTypedCallbackSink

/-! Use the completion and the actual number of invocations, including
the possibility of an early successful find, for the source checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackChangeComposition
open TypedCallbackChange
open TypedArrayWrite (Layout fromView fromHeap)
open TypedArrayUpdate (Image image)
open Objects.Assign (indexKey)
open GeneratorMeta (V)
open Flow.Linear (Code machine effect store sequence lookup_eq continue_eq expansion)
open Flow.VM (start)
open Objects.ArrayCallback (Trail Event)
open TypedArrayStates (callbackId)
variable {q : Task} {out : Trail Journal} {call : Objects.ArrayCallback.Invocation}
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
variable {k : Element} {f : Factory} {le : Bool}

def report (q : Task) (out : Trail Journal) : Code Unit TypedCallback.Target :=
  Flow.Linear.fetch (q.destination out) fun dest =>
    match out.result with
    | .normal v =>
      Flow.Linear.require (q.expected.getD v = v) <|
        Flow.Linear.require (q.count.getD out.heap.extra.calls = out.heap.extra.calls)
          (.done dest)
    | _ => .blocked "unexpected callback exception"

theorem report_iff {dest : TypedCallback.Target} :
    Flow.VM.Trace expansion (Flow.VM.start (report q out) ()) (Flow.VM.start (.done dest) ()) ↔
    q.destination out = some dest ∧
      (∃ v, out.result = .normal v ∧ q.expected.getD v = v) ∧
      q.count.getD out.heap.extra.calls = out.heap.extra.calls := by
  rw [Flow.VM.execution_iff,report]
  cases q.destination out with
  | none => exact ⟨fun no => (by cases no),fun r => by cases r.1⟩
  | some d =>
    rw [Flow.Linear.fetch]
    cases out.result with
    | typeError | throwValue =>
      constructor
      · intro no; cases no
      · rintro ⟨_,⟨_,no,_⟩,_⟩; cases no
    | normal v =>
      rw [Flow.Linear.require_iff,Flow.Linear.require_iff,Flow.Runs.done_iff]
      constructor
      · rintro ⟨value,count,rfl,_⟩; exact ⟨rfl,⟨_,rfl,value⟩,count⟩
      · rintro ⟨eq,⟨_,same,value⟩,count⟩
        cases eq; cases same
        exact ⟨value,count,rfl,rfl⟩

def Visit (q : Task) (k : Element) (f : Factory) (le : Bool) :=
  ∃ bytes out target,
    TypedFill.Initialized q.sample k f le bytes ∧ Loop q out ∧
    Physical q out (q.sample.snapshot k f le bytes) ∧
    Flow.VM.Trace expansion (Flow.VM.start (report q out) ()) (Flow.VM.start (.done target) ()) ∧
    TypedCallbackComposition.Sink k le target

theorem visit_iff : Visit q k f le ↔ TypedCallbackChange.Visit q k f le := by
  constructor
  · rintro ⟨bytes,out,target,ready,run,physical,observed,sink⟩
    obtain ⟨done,⟨v,exit,value⟩,count⟩ := report_iff.mp observed
    refine ⟨TypedCallback.lookup _ _,TypedCallback.identity _ _,
      bytes,out,target,v,TypedFill.initialized_iff.mp ready,done,
      TypedCallbackComposition.sink_iff.mp sink,loop_iff.mp run,physical_iff.mp physical,
      ?_,exit,value,count⟩
    intro event seen call named mode
    obtain ⟨h,answer,t,_,bound⟩ := run.issued seen named
    exact ⟨h,(answer,t),bound mode⟩
  · rintro ⟨_,_,bytes,out,target,v,ready,done,sink,run,physical,_,exit,value,count⟩
    exact ⟨bytes,out,target,TypedFill.initialized_iff.mpr ready,loop_iff.mpr run,
      physical_iff.mpr physical,report_iff.mpr ⟨done,⟨v,exit,value⟩,count⟩,
      TypedCallbackComposition.sink_iff.mpr sink⟩

end JsProof.Test262.TypedCallbackChangeComposition
