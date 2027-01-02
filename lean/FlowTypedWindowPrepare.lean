import FlowTypedRangePort
import ObjectTypedWindowPrepare

/-! slice and subarray take different snapshots on a detached view.
Both convert the start before the end and preserve all abrupt effects. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedWindows
open Objects (Heap Outcome)
open Objects.TypedArrays
open Objects.TypedArrays.Window (Method Request Span)
open Objects.TypedArrays.Ranges (Ops)
open Linear (Code effect sequence)
open TypedRanges (Port Models Action index endAt endAt_effect)
open Test262.TypedPrimitiveComposition (after after_effect)
variable {S : Type} {port : Port S} {ops : Ops S} {h t : Heap S}
  {w : Witness} {q : Request} {out : Objects.Completion Span}

def convert (port : Port S) (v : View) (q : Request) (n : Nat) : Action S Span :=
  after (port.number q.start) fun x => after (endAt port n q.stop) fun j =>
    .done (.normal ⟨index n x,j,Window.automatic v q⟩)

theorem convert_effect (m : Models port ops) (v : View) (q : Request) (n : Nat) (h : Heap S) :
    effect (convert port v q n) h = Window.convert ops v q n h := by
  unfold convert Window.convert
  apply after_effect (m.number q.start h)
  intro x u
  exact after_effect (endAt_effect m n q.stop u) (fun _ _ => rfl)

def prepare (port : Port S) (w : Witness) (q : Request) : Action S Span :=
  match Window.snapshot w q.method with
  | none => .done .typeError
  | some n => convert port w.view q n

theorem prepare_effect (m : Models port ops) (w : Witness) (q : Request) (h : Heap S) :
    effect (prepare port w q) h = Window.prepare ops w q h := by
  unfold prepare Window.prepare
  cases Window.snapshot w q.method with
  | none => rfl
  | some => exact convert_effect m _ _ _ h

theorem prepare_iff (m : Models port ops) :
    VM.Trace Linear.expansion (VM.start (prepare port w q) h) (VM.start (.done out) t) ↔
      Window.Prepared ops w q h (out,t) := by
  rw [Linear.trace_iff,prepare_effect m,Window.prepared_iff]

theorem joined {A : Type} {post : Objects.Completion Span → Code (Heap S) A} {x : A}
    (m : Models port ops) :
    VM.Trace Linear.expansion (VM.start ((prepare port w q).bind post) h) (VM.start (.done x) t) ↔
      ∃ result u, Window.Prepared ops w q h (result,u) ∧
        VM.Trace Linear.expansion (VM.start (post result) u) (VM.start (.done x) t) := by
  rw [VM.execution_iff,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (VM.execution_iff.symm.trans (prepare_iff m)) VM.execution_iff.symm

end JsProof.Flow.TypedWindows
