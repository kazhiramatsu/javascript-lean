import JModelAsyncBatch
import Test262AsyncTicks

/-!
Interleave visible clock labels with worker observations. The original
array length guard applies after dispatch and before issuing any task
commands. The snapshot and the final visible trace must both agree.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.TickClient
open Test262 Flow.Linear AsyncMachine
open AsyncTicks (World Tasks Op Cursor Job Mark issue pull dispatch)

def slots : Cell World Tasks where
  get s := s.tasks
  put s tasks := {s with tasks}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

theorem folded (ops : List AsyncTicks.Op) (tasks : Tasks) :
    ops.foldlM Op.apply tasks = issue tasks ops := by
  induction ops generalizing tasks with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldlM_cons,issue]
    cases a.apply tasks with
    | none => rfl
    | some t => exact ih t

def openLoop (p : AsyncTicks.Program) : Code World Unit :=
  fetch (pull p.mode p.hook p.payload (p.payload+1) false) fun packet =>
    let first := Cursor.mk (.waiting (p.payload+1) false packet.wait)
      ((.before :: packet.events).map Mark.work) p.ticks none []
    AsyncBatch.install slots Op.apply ⟨first,{}⟩ (AsyncTicks.start p packet)

theorem launch (p : AsyncTicks.Program) (seed : World) :
    effect (openLoop p) seed = (AsyncTicks.launch p).map (Prod.mk ()) := by
  rw [openLoop,Flow.Linear.lookup,AsyncTicks.launch]
  cases pull p.mode p.hook p.payload (p.payload+1) false with
  | none => rfl
  | some pkt =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [AsyncBatch.install_eq,folded]
    dsimp only [slots]
    cases issue {} (AsyncTicks.start p pkt) <;> rfl

def react (p : AsyncTicks.Program) (job : Job) : Code World Unit :=
  .read fun s =>
    fetch (dispatch p s.tasks.fresh s.cursor job) fun pair =>
    insist (decide ((pair.1.actual p).length < 4294967296)) <|
      AsyncBatch.commit slots Op.apply pair.2 fun t => {t with cursor:=pair.1}

theorem reacted (p : AsyncTicks.Program) (job : Job) (s : World) :
    effect (react p job) s = (AsyncTicks.handle p s job).map (Prod.mk ()) := by
  rw [react,effect,Flow.Linear.lookup,AsyncTicks.handle]
  cases dispatch p s.tasks.fresh s.cursor job with
  | none => rfl
  | some pair =>
    obtain ⟨next,ops⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [insist]
    unfold guard
    by_cases short : (next.actual p).length < 4294967296
    · rw [ite_eq_left (decide_eq_true short),ite_eq_left short,AsyncBatch.commit_eq,folded]
      dsimp only [slots]
      cases issue s.tasks ops <;> rfl
    · rw [ite_eq_right (mt of_decide_eq_true short),ite_eq_right short]
      rfl

def processor (p : AsyncTicks.Program) : LinearJobs.Processor World Job :=
  AsyncBatch.processor (AsyncTicks.engine p) (react p) (reacted p)

variable {W : Type} {w : W} {s t : World} {js : List Job} {p : AsyncTicks.Program}

def Runs (w : W) (p : AsyncTicks.Program) (s : World) (js : List Job) (t : World) :=
  ∀ seed, AsyncBatch.Path w (processor p) (openLoop p) (fun last => decide (last.valid p)) seed s js t

theorem run_iff : Runs w p s js t ↔ AsyncTicks.Execution p s js t := by
  rw [Runs,AsyncBatch.overwrite (launch p),decide_eq_true_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.start,h.steps,h.accepted⟩⟩

theorem effects (h : Runs w p s js t) : AsyncTicks.Post p s js t := (run_iff.mp h).effects

theorem file {Q R : Type} {sys : Flow.System W Q R} {mode : Bool} {src : String} :
    AsyncTicks.Pass mode src ↔
      Accepted sys w AsyncTicks.lexAll AsyncTicks.parse mode src
        (fun p => ∃ s js t, Runs w p s js t ∧ t.cursor.trace.filterMap Mark.clock = p.ticks ∧
          t.cursor.observed = some p.expected ∧ t.cursor.actual p = p.expected) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,q,lex,read,i,log,last,h⟩
    exact ⟨ts,q,lex,read,i,log,last,run_iff.mpr h,h.effects.ticks,h.effects.snapshot,h.effects.actual⟩
  · rintro ⟨ts,q,lex,read,i,log,last,h,_⟩
    exact ⟨ts,q,lex,read,i,log,last,run_iff.mp h⟩

end JsProof.JSCert.Registered.TickClient
