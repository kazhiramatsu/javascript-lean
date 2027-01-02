import JModelGeneratorPending

/-!
For generator resources, the only data verified by the client are
the snapshots and, in the synchronous branch, the final done flag.
The two queues draining and the single disposal call are consequences
of execution, independent of the client's expected observations.
-/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorRelease
open Test262 GeneratorResource AsyncMachine
open ModuleResource (Mode)
open Flow.Linear (Cell)

variable {W : Type} {w : W} {m : Mode} {b v : Bool} {s t : Actor} {jobs : List Job}

def Drains (w : W) (m : Mode) (b v : Bool) (s : Actor) (jobs : List Job) (t : Actor) :=
  ∀ seed, AsyncBatch.Path w (processor m v) (start m b) (fun _ => true) seed s jobs t

theorem drain_iff : Drains w m b v s jobs t ↔
    GeneratorResource.begin m b = some s ∧ Reactions.Runs (fifo m v) s jobs t := by
  rw [Drains,AsyncBatch.overwrite (launch m b),and_iff_left rfl]
  rfl

theorem completed (h : Drains w m b v s jobs t) :
    jobs = deliveries m ∧ t.history = jobs.map Prod.fst ∧
      Run m v s (duration m) t ∧ Closed m b v t := by
  obtain ⟨init,ran⟩ := drain_iff.mp h
  obtain ⟨same,path,steps⟩ := tags init ran
  obtain ⟨a,c,launched,history,closed⟩ := executed m b v
  cases Option.some.inj (launched.symm.trans init)
  obtain ⟨log,other,_⟩ := receipt history closed.2.2.1
  obtain ⟨rfl,rfl⟩ := ran.deterministic other
  exact ⟨same,path,steps ▸ counted ran,closed⟩

theorem once (h : Drains w m b v s jobs t) :
    t.fr.entry = none ∧ t.fr.calls = [ModuleResource.call] ∧
    t.requests.delivered = [(2,answer false),(5,answer true)] ∧ t.reports = [[]] := by
  obtain ⟨frame,_,_,_,_,_,sent,_,_,_,reports⟩ := (completed h).2.2.2
  rw [frame]
  exact ⟨rfl,rfl,sent,reports⟩

def Seen (w : W) (p : GeneratorResource.Program) (m : Mode) : Prop :=
  if p.asynchronous then
    ∃ first jobs last, Drains w m p.initial p.assigned first jobs last ∧
      jobs = deliveries m ∧ p.done = none ∧ last.fr.marks = p.snapshots
  else
    m = .sync ∧ ∃ done last, Ends (Cell.right.embed (ordinary p.assigned))
      (w,fresh p.initial) done (w,last) ∧ p.done = some done ∧ last.fr.marks = p.snapshots

theorem seen_iff {p : GeneratorResource.Program} : Seen w p m ↔ Checks p m := by
  unfold Seen Checks
  split
  · constructor
    · rintro ⟨a,log,c,h,_,ok⟩
      exact ⟨a,c,(drain_iff.mp h).1,(completed h).2.2.1,(completed h).2.2.2,ok⟩
    · rintro ⟨a,c,init,path,post,ok⟩
      obtain ⟨log,hist,_⟩ := receipt path post.2.2.1
      exact ⟨a,log,c,drain_iff.mpr ⟨init,hist⟩,(tags init hist).1,ok⟩
  · constructor
    · rintro ⟨same,d,t,h,obs⟩
      exact ⟨same,d,t,ordinary_iff.mp (preserved.mp h).2,obs⟩
    · rintro ⟨same,d,t,h,obs⟩
      exact ⟨same,d,t,preserved.mpr ⟨rfl,ordinary_iff.mpr h⟩,obs⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {asyncHelper strict : Bool} {src : String} :
    GeneratorResource.Pass asyncHelper strict src ↔
      Accepted sys w GeneratorResource.lexAll GeneratorResource.parse strict src
        (fun p => p.asynchronous = asyncHelper ∧ ∃ m, p.mode = some m ∧ Seen w p m) := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,p,lex,read,async,m,pick,run⟩
    exact ⟨ts,p,lex,read,async,m,pick,seen_iff.mpr run⟩
  · rintro ⟨ts,p,lex,read,async,m,pick,run⟩
    exact ⟨ts,p,lex,read,async,m,pick,seen_iff.mp run⟩

end JsProof.JSCert.Registered.GeneratorRelease
