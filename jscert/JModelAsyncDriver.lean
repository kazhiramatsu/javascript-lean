import JModelAsyncMachine
import JModelAsyncFifo
import FlowAsyncEdgeDriver

/-!
Lift a launch, FIFO processor and final check together. The VM keeps
all task slots, checks every operation in the handler plan and exposes
the exact history. A surrounding caller keeps its own state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.AsyncDriver
open Test262 Flow.Linear AsyncMachine
open AsyncEdge (Driver World)
open AsyncEdgeComposition (Implementation standard)
open LinearJobs (Processor)

variable {W S J K D : Type}

def processor (m : Processor S J) : Processor (W × S) J where
  fifo := AsyncFifo.beside m.fifo
  handle j := Cell.right.embed (m.handle j)
  job := by
    rintro j ⟨w,s⟩ ⟨u,t⟩
    rw [← trace_iff]
    change Ends (Cell.right.embed (m.handle j)) (w,s) () (u,t) ↔ _
    rw [preserved,relation,runs_iff,m.job]
    change _ ↔ (m.fifo.handle s j).map (fun v => (w,v)) = some (u,t)
    cases m.fifo.handle s j with
    | none =>
      constructor
      · rintro ⟨_,bad⟩; cases bad
      · intro bad; cases bad
    | some v =>
      constructor
      · rintro ⟨rfl,eq⟩; cases eq; rfl
      · intro eq; cases eq; exact ⟨rfl,rfl⟩

theorem framed {m : Processor S J} {init : Code S Unit} {accept : S → Bool}
    {w u : W} {seed s t : S} {js : List J} :
    LinearJobs.Trace (processor m) (Cell.right.embed init) (fun p => accept p.2)
      (w,seed) (w,s) js (u,t) ↔
      w = u ∧ LinearJobs.Trace m init accept seed s js t := by
  rw [LinearJobs.trace_iff,LinearJobs.trace_iff]
  have begin : effect (Cell.right.embed init) (w,seed) = some ((),w,s) ↔
      effect init seed = some ((),s) :=
    trace_iff.symm.trans (preserved.trans ((and_iff_right rfl).trans trace_iff))
  rw [begin]
  constructor
  · rintro ⟨start,jobs,ok⟩
    obtain ⟨eq,run⟩ := AsyncFifo.project jobs
    exact ⟨eq,start,run,ok⟩
  · rintro ⟨rfl,start,jobs,ok⟩
    exact ⟨start,AsyncFifo.lifted w jobs,ok⟩

variable {w : W} {d : Driver K D} {s t : World K D} {js : List (Async.Job K)}

def Path (w : W) (d : Driver K D) (s : World K D) (js : List (Async.Job K))
    (t : World K D) : Prop :=
  let m := standard d
  ∀ seed, LinearJobs.Trace (processor m.processor) (Cell.right.embed m.start)
    (fun p => decide (d.valid p.2)) (w,⟨seed,{}⟩) (w,s) js (w,t)

theorem path_iff : Path w d s js t ↔ AsyncEdge.Execution d s js t := by
  rw [← AsyncEdgeComposition.trace_iff]
  constructor
  · exact fun h seed => (framed.mp (h seed)).2
  · exact fun h seed => framed.mpr ⟨rfl,h seed⟩

theorem replace (m : Implementation d) : Path w d s js t ↔ m.Trace s js t :=
  path_iff.trans m.trace_iff.symm

def Executes (w : W) (d : Driver K D) := ∃ s js t, Path w d s js t

theorem executes_iff : Executes w d ↔ d.Passes :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => path_iff

theorem effects (h : Path w d s js t) :
    (∃ added, js = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added) ∧
      t.tasks.queue = [] ∧ t.tasks.unhandled = [] ∧
      ∀ fuel, d.run fuel = some t ↔ js.length ≤ fuel := by
  have tr := path_iff.mp h
  exact ⟨tr.queue,tr.steps.empty,tr.accepted.2,tr.replay⟩

end JsProof.JSCert.Registered.AsyncDriver
