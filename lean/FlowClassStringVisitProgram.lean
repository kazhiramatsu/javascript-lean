import FlowClassStringVisitAssert

/-! The completed VM returns the receiver, pre-call frame and full string trace. Its final frame contains the actual post-call heap and unchanged dispatch table. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringVisit.VisitFlow
open Objects
open Objects.Strings
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist insisting expectTrue Confirms)
open StringScripts (State World getter proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate fire fires)
open StringCalls (remember)
open StringFactory (keys)

def program (p : Program) : Task (ObjectId × Frame × Strings.Trace State) :=
  (prepare p.layout).bind fun i =>
    .read fun x =>
    (heap.embed (evaluate p i x)).bind fun out =>
      .done (i,x,out)

def Trace (p : Program) (i : ObjectId) (x : Frame) (out : Strings.Trace State) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (program p) start)
    (Flow.VM.start (.done (i,x,out)) ⟨out.heap,x.methods⟩)

theorem trace_iff {p i x out} :
    Trace p i x out ↔ Prepared p.layout i x ∧ Evidence p i x out := by
  rw [Trace,Flow.VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨j,f,prepared,read⟩
    obtain ⟨tr,w,made,done⟩ := Runs.bind_iff.mp (Runs.read_iff.mp read)
    cases done
    obtain ⟨_,hit,_⟩ := heap.frame.mp made
    exact ⟨prepare_iff.mp prepared,(evaluate_iff.mp hit).1⟩
  rintro ⟨built,seen⟩
  exact ⟨i,x,prepare_iff.mpr built,.read (.bind
    (heap.frame.mpr ⟨out.heap,evaluate_iff.mpr ⟨seen,rfl⟩,rfl⟩) .done)⟩

theorem unique {p i j f g a b} (first : Trace p i f a) (second : Trace p j g b) :
    i = j ∧ f = g ∧ a = b := by
  have same := Option.some.inj ((Flow.Linear.trace_iff.mp first).symm.trans
    (Flow.Linear.trace_iff.mp second))
  cases same
  exact ⟨rfl,rfl,rfl⟩

theorem effects {p i x out} (trace : Trace p i x out) :
    Effects (ops x.methods i) x.heap out.events out.result out.heap ∧
      ∃ updates, Written x.heap out.heap updates ∧ Agreed x.heap out.heap updates p.observations := by
  have seen := (trace_iff.mp trace).2
  exact ⟨Strings.effects seen.2.1,seen.2.2.2⟩

end JsProof.Test262.StringVisit.VisitFlow
