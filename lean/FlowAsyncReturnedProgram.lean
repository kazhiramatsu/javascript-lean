import FlowAsyncReturnedQueue

/-! No job budget is supplied to the machine. Dispatch, launch and
    quiescence determine the schedule, including denied private access. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncReturnedComposition
open Values
open AsyncReturned (Body Closure Client Seed State Verdict)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)


def initial : State := {world := {}}

def compile (p : AsyncReturned.Program) : Code (Client × List Job) :=
  (factory p).bind fun c =>
    (launch c.seed).bind fun _ =>
      (scheduler c).drain.bind fun jobs => .done (c,jobs)

def Trace (p : AsyncReturned.Program) (c : Client) (js : List Job) (s : State) : Prop :=
  Flow.VM.Trace expand (Flow.VM.start (compile p) initial) (Flow.VM.start (.done (c,js)) s)

def Success (p : AsyncReturned.Program) : Prop :=
  ∃ c js s, Trace p c js s ∧ s.world.verdict = .complete

variable {p : AsyncReturned.Program} {c : Client} {js : List Job} {s t : State}

theorem drain_iff :
    Flow.VM.Trace expand (Flow.VM.start (scheduler c).drain s) (Flow.VM.start (.done js) t) ↔
      QueueComposition.Executes c.engine s js t :=
  (installed c).equivalent

theorem execution_iff : Trace p c js t ↔ p.Execution c js t := by
  rw [Trace,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨a,u,created,remaining⟩
    obtain ⟨chosen,rfl⟩ := (factory_exact _).mp created
    obtain ⟨_,v,begin,drain⟩ := Runs.bind_iff.mp remaining
    obtain ⟨history,last,jobs,returned⟩ := Runs.bind_iff.mp drain
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp returned
    cases eq
    exact ⟨chosen,v,(launch_exact _ _ _).mp begin,(installed _).exact.mp jobs⟩
  · rintro ⟨chosen,v,start,steps⟩
    exact ⟨_,_,(factory_exact _).mpr ⟨chosen,rfl⟩,Runs.bind_iff.mpr
      ⟨(),v,(launch_exact _ _ _).mpr start,Runs.bind_iff.mpr ⟨_,_,(installed _).exact.mpr steps,.done⟩⟩⟩

theorem total (q : AsyncReturned.Program) : ∃ u, Trace q q.selected q.jobs u ∧ q.Post u := by
  obtain ⟨u,exec,post⟩ := q.total
  exact ⟨u,execution_iff.mpr exec,post⟩

theorem Trace.post (h : Trace p c js t) :
    c = p.selected ∧ js = p.jobs ∧ p.Post t :=
  AsyncReturned.Program.postcondition (execution_iff.mp h)

theorem Trace.unique {d : Client} {ks : List Job} (a : Trace p c js s) (b : Trace p d ks t) :
    c = d ∧ js = ks ∧ s = t := by
  have same := a.post.1.trans b.post.1.symm
  cases same
  exact ⟨rfl,Client.unique (execution_iff.mp a).2 (execution_iff.mp b).2⟩

theorem Trace.cost (h : Trace p c js t) : js.length = c.seed.time := by
  rw [h.post.2.1,h.post.1,p.time]

theorem Trace.once (h : Trace p c js t) (token : Nat) :
    PromiseMethod.wins token t.world.trace ≤ 1 := (execution_iff.mp h).2.atMostOnce token

theorem success_iff : Success p ↔ p.Passes := by
  constructor
  · rintro ⟨c,js,t,h,ok⟩; exact ⟨c,js,t,execution_iff.mp h,ok⟩
  · rintro ⟨c,js,t,h,ok⟩; exact ⟨c,js,t,execution_iff.mpr h,ok⟩

theorem check_iff : p.check = true ↔ Success p := p.check_iff.trans success_iff.symm

theorem refuted (bad : p.check = false) :
    ¬ Success p ∧ ∃ d ks u, Trace p d ks u ∧ p.Post u ∧ u.world.verdict ≠ .complete := by
  obtain ⟨no,d,ks,u,h,post,bad⟩ := AsyncReturned.Program.refuted bad
  exact ⟨fun ok => no (success_iff.mp ok),d,ks,u,execution_iff.mpr h,post,bad⟩

end JsProof.Test262.AsyncReturnedComposition
