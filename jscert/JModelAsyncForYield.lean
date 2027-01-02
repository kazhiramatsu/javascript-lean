import JModelAsyncBatch
import Test262AsyncForYield

/-!
Yield during an active for-await head leaves the first request
observable. The continuation may complete by next, return or throw.
Keep the two promise slots and the final observer on the same run.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ForYieldClient
open Test262 Flow.Linear
open AsyncForYield (World Tasks Job issue dispatch notify)

def slots : Cell World Tasks where
  get s := s.tasks
  put s tasks := {s with tasks}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

theorem folded (ops : List AsyncForYield.Op) (tasks : Tasks) :
    ops.foldlM AsyncForYield.Op.apply tasks = issue tasks ops := by
  induction ops generalizing tasks with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldlM_cons,issue]
    cases a.apply tasks with
    | none => rfl
    | some t => exact ih t

def openLoop (strict : Bool) (p : AsyncForYield.Program) : Code World Unit :=
  fetch (AsyncForWrite.initial p.base strict false) fun input =>
    AsyncBatch.install slots AsyncForYield.Op.apply {input,tasks:={}} (AsyncForYield.start p input)

theorem launch (strict : Bool) (p : AsyncForYield.Program) (seed : World) :
    effect (openLoop strict p) seed = (AsyncForYield.launch strict p).map (Prod.mk ()) := by
  rw [openLoop,Flow.Linear.lookup,AsyncForYield.launch]
  cases AsyncForWrite.initial p.base strict false with
  | none => rfl
  | some input =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [AsyncBatch.install_eq,folded]
    dsimp only [slots]
    cases issue {} (AsyncForYield.start p input) <;> rfl

def react (strict : Bool) (p : AsyncForYield.Program) (job : Job) : Code World Unit :=
  .read fun s =>
    fetch (dispatch strict p s.input s.tasks.fresh s.phase job) fun pair =>
      AsyncBatch.commit slots AsyncForYield.Op.apply pair.2 fun t =>
        {t with phase:=pair.1,host:=notify t.host job.1}

theorem reacted (strict : Bool) (p : AsyncForYield.Program) (job : Job) (s : World) :
    effect (react strict p job) s = (AsyncForYield.handle strict p s job).map (Prod.mk ()) := by
  rw [react,effect,Flow.Linear.lookup,AsyncForYield.handle]
  cases dispatch strict p s.input s.tasks.fresh s.phase job with
  | none => rfl
  | some pair =>
    obtain ⟨phase,ops⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [AsyncBatch.commit_eq,folded]
    dsimp only [slots]
    cases issue s.tasks ops <;> rfl

def processor (strict : Bool) (p : AsyncForYield.Program) : LinearJobs.Processor World Job :=
  AsyncBatch.processor (AsyncForYield.engine strict p) (react strict p) (reacted strict p)

variable {W : Type} {w : W} {s t : World} {js : List Job} {p : AsyncForYield.Program} {mode : Bool}

def Runs (w : W) (mode : Bool) (p : AsyncForYield.Program) (s : World) (js : List Job) (t : World) :=
  ∀ seed, AsyncBatch.Path w (processor mode p) (openLoop mode p)
    (fun last => decide last.valid) seed s js t

theorem run_iff : Runs w mode p s js t ↔ AsyncForYield.Execution p mode s js t := by
  rw [Runs,AsyncBatch.overwrite (launch mode p),decide_eq_true_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.start,h.steps,h.accepted⟩⟩

theorem effects (h : Runs w mode p s js t) :
    ∃ obs, AsyncForYield.Post p mode s js t obs := (run_iff.mp h).effects

theorem file {Q R : Type} {sys : Flow.System W Q R} {src : String} :
    AsyncForYield.Pass mode src ↔
      Accepted sys w AsyncForYield.lexAll AsyncForYield.parse mode src
        (fun q => ∃ first jobs last, ∃ obs : AsyncForYield.Summary, Runs w mode q first jobs last ∧
          jobs.flatMap AsyncForYield.marks = obs.path q ++ [.done] ∧
          last.tasks.lookup 0 = some (.settled (AsyncForYield.ready 0)) ∧
          0 < obs.last.call.id ∧ last.tasks.lookup obs.last.call.id =
            some (.settled (AsyncForYield.reply obs.last.call.id obs.last.result)) ∧
          last.host.reports = [Async.undef]) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,q,lex,read,i,log,last,h⟩
    obtain ⟨obs,post⟩ := h.effects
    exact ⟨ts,q,lex,read,i,log,last,obs,run_iff.mpr h,post.trace,post.first,post.distinct,
      post.second,post.notified⟩
  · rintro ⟨ts,q,lex,read,i,log,last,obs,h,_⟩
    exact ⟨ts,q,lex,read,i,log,last,run_iff.mp h⟩

end JsProof.JSCert.Registered.ForYieldClient
