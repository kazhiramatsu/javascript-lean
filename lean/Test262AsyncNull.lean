import Test262AsyncNullMachine

/-! The async helper forwards success only after both assertions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncNull
open AsyncEdge (Execution)

structure Post (p : Program) (s : World) (jobs : List Job) (t : World) : Prop where
  execution : Execution p.driver s jobs t
  initial : s.data = .pulling (opened p {})
  final : t.data = .notified (summary p) Async.undef
  method : p.getter = .null ∨ p.getter = .undef
  checks : successful p
  iterations : (summary p).heap.extra.iterations = 1
  gets : (summary p).heap.extra.writes = 1
  calls : (summary p).heap.extra.calls = [⟨2,.object 0,[]⟩,⟨3,.object 1,[]⟩,⟨5,.object 1,[]⟩]
  trace : jobs = [(.resume,ready),(.helper,Async.unitResult)]
  queue : t.tasks.queue = [] ∧ t.tasks.unhandled = []
  fifo : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  exactFuel : ∀ n, p.driver.run n = some t ↔ 2 ≤ n

theorem observed {p : Program} {s : Phase} (inv : Invariant p s)
    (acceptedReport : accepted s = true) :
    s = .notified (summary p) Async.undef ∧ forward (report p).result = Async.undef := by
  cases s with
  | pulling | waiting => cases acceptedReport
  | notified seen v =>
    obtain ⟨same,reported⟩ := inv
    have eq : v = Async.undef := of_decide_eq_true acceptedReport
    exact ⟨by rw [same,eq],reported.symm.trans eq⟩

theorem keep_jobs (xs : List Job) : xs.map id = xs := by
  induction xs with
  | nil => rfl
  | cons j jobs ih =>
    change j :: jobs.map id = j :: jobs
    rw [ih]

theorem effects {p : Program} {s t : World} {jobs : List Job}
    (safe : p.SafeInput) (h : Execution p.driver s jobs t) : Post p s jobs t := by
  have initial : s.data = .pulling (opened p {}) := by
    obtain ⟨ops,h⟩ := (AsyncEdge.sent h.start).1
    change launch p = some (s.data,ops) at h
    rw [launch,reached_next] at h
    exact (Prod.mk.inj (Option.some.inj h)).1.symm
  obtain ⟨inv,history⟩ := h.post (Invariant p) (path p) id
    (fun _ _ start => started start)
    (fun _ _ _ _ _ step => advanced step)
  obtain ⟨final,ok⟩ := observed inv h.accepted.1
  obtain ⟨getter,passed⟩ := comparison safe ok
  rw [final,path,passed.2.2,keep_jobs] at history
  refine ⟨h,initial,final,getter,passed,rfl,rfl,rfl,history.symm,⟨h.steps.empty,h.accepted.2⟩,
    h.queue,?_⟩
  intro n
  rw [h.replay,← history]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ p.driver.Passes

theorem pass {src header body : String} {tokens : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok tokens) (parsed : parse tokens = some p)
    (checked : p.check = true) (strict : Bool) :
    Pass strict (script strict src) :=
  ⟨tokens,p,lexedWith lexAll bind comment tokenized strict,parsed,
    AsyncEdge.Driver.checked checked⟩

theorem Pass.effects {strict : Bool} {source : String} (h : Pass strict source) :
    ∃ ts p s jobs t, LexedWith lexAll strict source ts ∧ parse ts = some p ∧
      Post p s jobs t := by
  obtain ⟨ts,p,lex,read,s,jobs,t,ok⟩ := h
  exact ⟨ts,p,s,jobs,t,lex,read,AsyncNull.effects (parse_safe read) ok⟩

end JsProof.Test262.AsyncNull
