import Test262AwaitOrderJobs

/-!
An accepted run checks the arrays once against the actual prefix at the assertion, reaches that same final array and fulfills every issued promise. Only the synchronous-prefix example has a left-side entry before the independent executor starts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitOrder
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open AwaitReaction (numeric receiver resolve suspend dispatch)
open AwaitReaction.Deferred (Batch Driver Execution)

theorem complete {s : Async.State K} {n : Nat} (ok : fulfilled s n = true) :
    ∀ i, i < n → ∃ x, s.lookup i = some (.settled (.fulfilled x)) := by
  induction n with
  | zero => intro i h;exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [fulfilled] at ok
    cases found : s.lookup n with
    | none => rw [found] at ok;cases ok
    | some result =>
      rw [found] at ok
      cases result with
      | pending => cases ok
      | settled r =>
        cases r with
        | rejected => cases ok
        | fulfilled v =>
          intro i h
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with lt|eq
          · exact ih ok i lt
          · subst i;exact ⟨v,found⟩

theorem startup (ok : start p = some (d,ops)) :
    ops = begin p ∧ d.path = [] ∧ d.calls = 0 ∧ d.compared = [] ∧ d.reports = [] ∧
    ∃ before, initial p.mode = some before ∧ d.actual = before ++ [p.firstPromise] := by
  unfold start at ok
  obtain ⟨_,_,ok⟩ := bind_some ok
  obtain ⟨before,first,ok⟩ := bind_some ok
  cases ok;exact ⟨rfl,rfl,rfl,rfl,rfl,before,first,rfl⟩

theorem history (ok : Execution (driver p) s jobs t) : t.data.path = jobs.map event := by
  refine (ok.post (fun _ => True) Data.path event (fun _ _ h =>
      ⟨trivial,(startup (p:=p) h).2.1⟩) ?_).2
  intro fresh d j u ops h _
  change react p fresh d j = some (u,ops) at h
  unfold react at h
  obtain ⟨⟨_,_⟩,_,h⟩ := bind_some h
  cases h; exact ⟨trivial,rfl⟩

structure Ended (p : Program) (s : State) (jobs : List Job) (t : State) : Prop where
  execution : Execution (driver p) s jobs t
  prepared : Prepared p.mode
  sequence : jobs.map event = p.mode.events
  sync : ∃ before, initial p.mode = some before ∧ s.data.actual = before ++ [p.firstPromise]
  countsBefore : s.data.calls = 0 ∧ s.data.compared = [] ∧ s.data.reports = []
  queue : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  empty : t.tasks.queue = [] ∧ t.tasks.unhandled = []
  settled : ∀ i, i < t.tasks.fresh → ∃ x, t.tasks.lookup i = some (.settled (.fulfilled x))
  calls : t.data.calls = p.mode.calls
  once : t.data.compared = [(t.data.actual,t.data.wanted)]
  exact : t.data.actual = t.data.wanted ∧ expected p.mode p.wanted = some t.data.wanted
  compared : Compared t.data.actual t.data.wanted
  asserted : t.data.counts = counts p.mode
  done : t.data.reports = [[.scalar .undef]]

theorem ended (ok : Execution (driver p) s jobs t) : Ended p s jobs t := by
  obtain ⟨_,order,called,once,eq,small,values,reports,wanted,all⟩ :=
    of_decide_eq_true ok.accepted.1
  obtain ⟨_,first⟩ := (AwaitReaction.Deferred.sent ok.start).1
  obtain ⟨_,_,zero,checks,none,before⟩ := startup (p:=p) first
  exact ⟨ok,prepared _,(history ok).symm.trans order,before,⟨zero,checks,none⟩,ok.queue,
    ⟨ok.steps.empty,ok.accepted.2⟩,complete all,called,once,⟨eq,wanted⟩,
    arrays eq small,values,reports⟩

theorem Ended.length (h : Ended p s jobs t) : jobs.length = p.mode.events.length := by
  have size := congrArg List.length h.sequence
  rw [List.length_map] at size
  exact size

theorem Ended.budget (h : Ended p s jobs t) (n : Nat) :
    (driver p).run n = some t ↔ p.mode.events.length ≤ n := by
  rw [h.execution.replay n,h.length]

theorem approved_iff :
    approved p = true ↔ ∃ s jobs t, Ended p s jobs t := by
  constructor
  · intro h
    obtain ⟨s,jobs,t,ok⟩ := AwaitReaction.Deferred.Driver.checked h
    exact ⟨s,jobs,t,ended ok⟩
  · rintro ⟨s,jobs,t,ok⟩
    unfold approved AwaitReaction.Deferred.Driver.check
    rw [(ok.budget _).mpr (Nat.le_refl _),Option.any_some]
    exact decide_eq_true ok.execution.accepted

theorem native_order (h : Ended p s jobs t) (mode : p.mode = .patched n label) :
    jobs.map event = [.resume,.other,.verify,.done] ∧ t.data.calls = 0 ∧ Patched :=
  ⟨h.sequence.trans (congrArg Mode.events mode),h.calls.trans (congrArg Mode.calls mode),installed⟩

theorem thenable_order (h : Ended p s jobs t) (mode : p.mode = .counter label tail) :
    jobs.map event = weave tail ++ [.verify,.done] ∧ t.data.calls = tail.length+1 ∧
    jobs.length = 4*tail.length+5 ∧ Ordinary := by
  refine ⟨h.sequence.trans (congrArg Mode.events mode),
    h.calls.trans (congrArg Mode.calls mode),?_,installed_ordinary⟩
  rw [h.length,mode,Mode.events,List.length_append,blocks]
  rfl

theorem synchronous_order (h : Ended p s jobs t) (mode : p.mode = .synchronous n label) :
    ∃ out, encode label n = some out ∧ s.data.actual = [out,p.firstPromise] ∧
      jobs.map event = [.resume,.other,.verify,.done] := by
  obtain ⟨before,init,seen⟩ := h.sync
  rw [mode,initial] at init
  obtain ⟨out,eq,init⟩ := bind_some init
  cases init
  exact ⟨out,eq,seen,h.sequence.trans (congrArg Mode.events mode)⟩

end JsProof.Test262.AwaitOrder
