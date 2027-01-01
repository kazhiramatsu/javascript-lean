import FlowAsyncYieldStarIssue

/-! The scheduler only sees the queued jobs. It never reads the
    expected schedule. Compare the recorded history after quiescence
    and check each terminal observation separately. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncYieldStarComposition
open AsyncYieldStar (World Data Heap Tasks Job Op Tag Transition Setup Reply Request Round Binding)
open Flow (Runs)


def scheduler (p : AsyncYieldStar.Program) :
    QueueComposition.Scheduler World Job AsyncYieldStar.Program (List Job) :=
  ⟨p,id,some,fun _ => rfl,handleJob p⟩

def expand (p : AsyncYieldStar.Program) := (scheduler p).dispatch p.engine
abbrev machine := Flow.plain expand

theorem installed (p : AsyncYieldStar.Program) : (scheduler p).Fits p.engine machine :=
  ⟨fun _ => trivial,rfl,fun _ _ _ => job_iff⟩

def run (p : AsyncYieldStar.Program) : Code (World × List Job) :=
  (launch p).bind fun _ =>
    .read fun first => (scheduler p).drain.bind fun js => .done (first,js)

def check (p : AsyncYieldStar.Program) (js : List Job) : Code Unit :=
  .read fun t =>
    demand (js.map AsyncYieldStar.label = p.order) <|
    demand (t.data.phase = .completed) <|
    demand (t.data.active.isNone = true) <|
    demand (t.data.requests = p.rounds.map Round.request) <|
    demand (t.data.replies = p.replies) <|
    demand (t.data.claims = true) <|
    demand (t.data.heap.extra = p.effects) <|
    demand (t.data.signals = [Async.undef]) <|
    demand (t.tasks.unhandled = []) (.done ())

def compile (p : AsyncYieldStar.Program) : Code (World × List Job) :=
  (run p).bind fun log => (check p log.2).bind fun _ => .done log

def Trace (w : World) (p : AsyncYieldStar.Program) (first : World) (js : List Job) (t : World) :=
  Flow.VM.Trace expand (Flow.VM.start (compile p) w) (Flow.VM.start (.done (first,js)) t)

variable {p : AsyncYieldStar.Program} {s t w : World} {js : List Job}

theorem drain_iff :
    Flow.VM.Trace expand (Flow.VM.start (scheduler p).drain s)
        (Flow.VM.start (.done js) t) ↔ QueueComposition.Executes p.engine s js t :=
  (installed p).equivalent

theorem run_iff : Runs machine (run p) w (s,js) t ↔
    p.launch = some s ∧ Reactions.Runs p.engine s js t := by
  rw [run,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,issued,rest⟩
    obtain ⟨_,_,jobs,last⟩ := Runs.bind_iff.mp (Runs.read_iff.mp rest)
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp last
    cases eq
    exact ⟨launch_iff.mp issued,(installed _).exact.mp jobs⟩
  · rintro ⟨first,drained⟩
    exact ⟨(),_,launch_iff.mpr first,
      .read (Runs.bind_iff.mpr ⟨_,_,(installed _).exact.mpr drained,.done⟩)⟩

theorem demand_iff {ok : Prop} [Decidable ok] {k : Code Unit} :
    Runs machine (demand ok k) s () t ↔ ok ∧ Runs machine k s () t := by
  unfold demand
  by_cases h : ok
  · rw [ite_eq_left h,and_iff_right h]
  · rw [ite_eq_right h]
    constructor
    · intro bad; cases bad
    · exact fun bad => False.elim (h bad.1)

theorem check_iff :
    Runs machine (check p js) s () t ↔ js.map AsyncYieldStar.label = p.order ∧
      p.Accept s ∧ s = t := by
  rw [check,Runs.read_iff,demand_iff,demand_iff,demand_iff,demand_iff,demand_iff,
    demand_iff,demand_iff,demand_iff,demand_iff,Runs.done_iff,and_iff_right rfl]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,t⟩; exact ⟨a,⟨b,c,d,e,f,g,h,i⟩,t⟩
  · rintro ⟨a,⟨b,c,d,e,f,g,h,i⟩,t⟩; exact ⟨a,b,c,d,e,f,g,h,i,t⟩

theorem execution_iff : Trace w p s js t ↔ AsyncYieldStar.Post p s t js := by
  rw [Trace,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨first,history⟩,u,issued,tail⟩
    obtain ⟨_,_,test,last⟩ := Runs.bind_iff.mp tail
    cases last
    obtain ⟨order,accept,rfl⟩ := check_iff.mp test
    obtain ⟨start,steps⟩ := run_iff.mp issued
    have passed : p.Passes := ⟨_,⟨_,_,start,steps,order⟩,accept⟩
    obtain ⟨_,_,_,post⟩ := passed.evidence
    cases Option.some.inj (start.symm.trans post.launch)
    obtain ⟨rfl,rfl⟩ := steps.deterministic post.steps
    exact post
  · intro h
    have accept : p.Accept t := ⟨h.completed,h.idle,h.requests,h.replies,h.assertions,
      h.effects,h.once,h.handled⟩
    exact ⟨(s,js),t,run_iff.mpr ⟨h.launch,h.steps⟩,Runs.bind_iff.mpr
      ⟨(),t,check_iff.mpr ⟨h.ordered,accept,rfl⟩,.done⟩⟩

end JsProof.Test262.AsyncYieldStarComposition
