import Test262AsyncFromSyncClient

/-!
Positive execution certificates require full queue quiescence, all
intermediate observation effects, an exact callback and assertion log,
and no unhandled rejection. The budget is solely a discovery limit.
The resulting FIFO derivation has no fuel premise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromSync
def Expect.reply : Expect → Result → Bool
  | .saved, .reject .saved | .typeError, .reject (.fault _) => true
  | .completed v, .item w true | .value v, .item w true => decide (v = w)
  | _, _ => false

/-- The middle request must actually finish the iterator. The later
    pull must observe a closed generator, not an extra yield. -/
def nestedReplies (test : Expect) : List Result → Bool
  | [.item _ false,r,.item .undef true] => test.reply r
  | _ => false

def replies : Use → List Result → Bool
  | .promise, [.item .undef true] | .single .shape, [.item .undef true] => true
  | .single .saved, [.reject .saved] => true
  | .single (.value v), [.item w false] => decide (v = w)
  | .nested _ expect, rs => nestedReplies expect rs
  | _, _ => false

theorem nested_replies {q test rs} (ok : replies (.nested q test) rs = true) :
    ∃ v r, rs = [.item v false,r,.item .undef true] ∧ test.reply r = true := by
  change nestedReplies test rs = true at ok
  unfold nestedReplies at ok
  split at ok <;> first | cases ok | exact ⟨_,_,rfl,ok⟩

def Program.post (p : Program) (s : World) : Bool :=
  decide (s.active = none) && decide (s.phase = p.expectedPhase) &&
  s.tasks.unhandled.isEmpty && decide (s.requests = p.requests) &&
  decide (s.events = p.steps.flatMap Step.events) &&
  decide (s.results = p.steps.map Step.result) && replies p.use s.results &&
  decide (s.extra.reactions = p.reactions) && decide (s.extra.reports = p.reports) &&
  decide (s.extra.checks = p.expected) && s.extra.checks.all Observation.ok

structure Post (p : Program) (s : World) : Prop where
  idle : s.active = none
  phase : s.phase = p.expectedPhase
  handled : s.tasks.unhandled = []
  requests : s.requests = p.requests
  ordered : s.events = p.steps.flatMap Step.events
  settled : s.results = p.steps.map Step.result
  replies : AsyncFromSync.replies p.use s.results = true
  reactions : s.extra.reactions = p.reactions
  notices : s.extra.reports = p.reports
  trace : s.extra.checks = p.expected
  good : ∀ o ∈ s.extra.checks, o.good

theorem Program.post_iff (p : Program) (s : World) :
    p.post s = true ↔ Post p s := by
  unfold post
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff,Values.checked_all]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩,j⟩,k⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,fun o ho => o.ok_iff.mp (k o ho)⟩
  · intro k
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k.idle,k.phase⟩,k.handled⟩,k.requests⟩,k.ordered⟩,
      k.settled⟩,k.replies⟩,k.reactions⟩,k.notices⟩,k.trace⟩,fun o ho => o.ok_iff.mpr (k.good o ho)⟩

def Program.checkWithin (p : Program) (budget : Nat) : Bool :=
  match p.start with
  | none => false
  | some s =>
    match p.machine.run s budget with
    | none => false
    | some t => p.post t

def Program.check (p : Program) := p.checkWithin 24

def Program.Pass (p : Program) : Prop :=
  ∃ s jobs t, p.start = some s ∧ Reactions.Runs p.machine s jobs t ∧ Post p t ∧
    t.tasks.queue = []

theorem Program.check_iff (p : Program) (n : Nat) :
    p.checkWithin n = true ↔
      ∃ s jobs t, p.start = some s ∧ Reactions.Runs p.machine s jobs t ∧
        Post p t ∧ jobs.length ≤ n := by
  constructor
  · intro checked
    unfold checkWithin at checked
    cases start : p.start with
    | none => rw [start] at checked; cases checked
    | some s =>
      rw [start] at checked
      change (match p.machine.run s n with | none => false | some t => p.post t) = true at checked
      cases run : p.machine.run s n with
      | none => rw [run] at checked; cases checked
      | some t =>
        rw [run] at checked
        obtain ⟨jobs,h,len⟩ := Reactions.Engine.sound run
        exact ⟨s,jobs,t,rfl,h,(p.post_iff t).mp checked,len⟩
  · rintro ⟨s,jobs,t,start,h,good,le⟩
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold checkWithin
    rw [start]
    dsimp only
    rw [h.replay extra]
    exact (p.post_iff t).mpr good

theorem Program.sound {p : Program} (h : p.check = true) : p.Pass := by
  obtain ⟨s,jobs,t,start,run,post,_⟩ := (p.check_iff 24).mp h
  exact ⟨s,jobs,t,start,run,post,run.empty⟩

theorem Program.unique {p : Program} (h : p.Pass) :
    ∃ s jobs t, p.start = some s ∧ Post p t ∧
      (∀ more, p.machine.run s (jobs.length + more) = some t) ∧
      ∀ other u, Reactions.Runs p.machine s other u → other = jobs ∧ u = t := by
  obtain ⟨s,jobs,t,start,run,post,_⟩ := h
  exact ⟨s,jobs,t,start,post,run.replay,fun _ _ h' => h'.deterministic run⟩

end JsProof.Test262.AsyncFromSync
