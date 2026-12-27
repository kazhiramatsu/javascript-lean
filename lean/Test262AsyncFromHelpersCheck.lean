import Test262AsyncFromHelpersLaws

/-!
A successful run requires the full observer state, exact count and
constructor checks, one zero-argument report, an actual fulfilled test
capability and quiescence. The job budget is only a search parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
def traceOK (p : Program) (s : World) : Bool :=
  decide (World.requests s = p.requests) &&
  decide (World.events s = p.plan.flatMap AsyncFromSync.Step.events) &&
  decide (World.results s = p.plan.map AsyncFromSync.Step.result) &&
  replies p p.scenario (World.results s) && decide (s.extra.reactions = schedule p.scenario) &&
  decide (s.extra.probes = p.expected) && s.extra.probes.all Probe.ok

structure Observed (p : Program) (s : World) : Prop where
  requests : World.requests s = p.requests
  ordered : World.events s = p.plan.flatMap AsyncFromSync.Step.events
  settled : World.results s = p.plan.map AsyncFromSync.Step.result
  replies : AsyncFromHelpers.replies p p.scenario (World.results s) = true
  reactions : s.extra.reactions = schedule p.scenario
  trace : s.extra.probes = p.expected
  good : ∀ probe ∈ s.extra.probes, probe.Good

theorem trace_iff (p : Program) (s : World) : traceOK p s = true ↔ Observed p s := by
  unfold traceOK
  simp only [Bool.and_eq_true,decide_eq_true_eq,Values.checked_all]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩
    exact ⟨a,b,c,d,e,f,fun o ho => o.ok_iff.mp (g o ho)⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h.requests,h.ordered⟩,h.settled⟩,h.replies⟩,h.reactions⟩,h.trace⟩,
      fun o ho => o.ok_iff.mpr (h.good o ho)⟩

def Program.post (p : Program) (s : World) : Bool :=
  World.idle s && decide (s.active = none) && decide (s.phase = .completed) &&
  s.tasks.unhandled.isEmpty && decide (p.measure s = p.watch.expected) &&
  decide (s.extra.iterations = iterations p.scenario) &&
  decide (s.extra.caught = caught p.scenario) &&
  decide (s.extra.reports = [none]) && traceOK p s

structure Post (p : Program) (s : World) : Prop where
  main : s.tasks.lookup 0 = some (.settled succeed)
  idle : s.active = none
  phase : s.phase = .completed
  handled : s.tasks.unhandled = []
  measured : p.measure s = p.watch.expected
  entries : s.extra.iterations = iterations p.scenario
  trapped : s.extra.caught = caught p.scenario
  reports : s.extra.reports = [none]
  observed : Observed p s

theorem idle_iff (s : World) :
    World.idle s = true ↔ s.tasks.lookup 0 = some (.settled succeed) := by
  constructor
  · intro h
    unfold World.idle at h
    cases table : s.tasks.lookup 0 with
    | none => rw [table] at h; cases h
    | some entry =>
      rw [table] at h
      cases entry with
      | pending => cases h
      | settled result =>
        cases result with
        | rejected => cases h
        | fulfilled value =>
          cases value with
          | scalar d => cases d <;> first | rfl | cases h
          | _ => cases h
  · intro h
    rw [World.idle,h]
    rfl

theorem Program.post_iff (p : Program) (s : World) : p.post s = true ↔ Post p s := by
  unfold post
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,idle_iff,trace_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩
    exact ⟨a,b,c,d,e,f,g,h,i⟩
  · intro k
    exact ⟨⟨⟨⟨⟨⟨⟨⟨k.main,k.idle⟩,k.phase⟩,k.handled⟩,k.measured⟩,
      k.entries⟩,k.trapped⟩,k.reports⟩,k.observed⟩

/-- Counter values at the boundary between asyncTest returning and the
    first host checkpoint. Only a synchronous constructor failure on the
    initial request has already triggered finally or return. -/
def Program.opening (p : Program) : Option Nat :=
  match p.scenario, p.watch, p.g.iter.next with
  | .loop _, .arity .next, _ => some 0
  | .direct _, _, .object (.values false (.poisoned _)) => p.watch.expected
  | _, _, _ => p.watch.initial

def Program.checkWithin (p : Program) (budget : Nat) : Bool :=
  match p.start with
  | none => false
  | some s =>
    match p.machine.run s budget with
    | none => false
    | some t => decide (p.measure s = p.opening) && p.post t

def Program.check (p : Program) := p.checkWithin 24

def Program.Pass (p : Program) : Prop :=
  ∃ s jobs t, p.start = some s ∧ p.measure s = p.opening ∧ Reactions.Runs p.machine s jobs t ∧ Post p t ∧
    t.tasks.queue = []

theorem Program.check_iff (p : Program) (n : Nat) :
    p.checkWithin n = true ↔
      ∃ s jobs t, p.start = some s ∧ p.measure s = p.opening ∧ Reactions.Runs p.machine s jobs t ∧
        Post p t ∧ jobs.length ≤ n := by
  constructor
  · intro checked
    unfold checkWithin at checked
    cases start : p.start with
    | none => rw [start] at checked; cases checked
    | some s =>
      rw [start] at checked
      change (match p.machine.run s n with | none => false | some t => decide (p.measure s = p.opening) && p.post t) = true at checked
      cases run : p.machine.run s n with
      | none => rw [run] at checked; cases checked
      | some t =>
        rw [run] at checked
        obtain ⟨jobs,h,len⟩ := Reactions.Engine.sound run
        dsimp only at checked
        rw [Bool.and_eq_true,decide_eq_true_eq] at checked
        exact ⟨s,jobs,t,rfl,checked.1,h,(p.post_iff t).mp checked.2,len⟩
  · rintro ⟨s,jobs,t,start,before,h,good,le⟩
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold checkWithin
    rw [start]
    dsimp only
    rw [h.replay extra]
    dsimp only
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨before,(p.post_iff t).mpr good⟩

theorem Program.sound {p : Program} (h : p.check = true) : p.Pass := by
  obtain ⟨s,jobs,t,start,before,run,post,_⟩ := (p.check_iff 24).mp h
  exact ⟨s,jobs,t,start,before,run,post,run.empty⟩

theorem Program.unique {p : Program} (h : p.Pass) :
    ∃ s jobs t, p.start = some s ∧ Post p t ∧
      (∀ more, p.machine.run s (jobs.length + more) = some t) ∧
      ∀ other u, Reactions.Runs p.machine s other u → other = jobs ∧ u = t := by
  obtain ⟨s,jobs,t,start,before,run,post,_⟩ := h
  exact ⟨s,jobs,t,start,post,run.replay,fun _ _ h' => h'.deterministic run⟩

end JsProof.Test262.AsyncFromHelpers
