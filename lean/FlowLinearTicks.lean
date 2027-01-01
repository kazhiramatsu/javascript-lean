import FlowLinearJobs

/-!
Stop after exactly n dequeue operations, before the next observer runs.
Attempting another dequeue on an empty queue fails. An arbitrary cut in
a successful drain thus exposes a state and a suffix of the same jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.LinearJobs
open Flow (Runs)
variable {S J : Type}

def tick (m : Processor S J) : Code S J Unit :=
  .read fun s => match m.fifo.queue s with
  | [] => .blocked "expected queued job"
  | j :: _ => .write (m.fifo.pop s) (embed (m.handle j))

def ticks (m : Processor S J) : Nat → Code S J Unit
  | 0 => .done ()
  | n+1 => (tick m).bind fun _ => ticks m n

def Prefix (m : Processor S J) (s : S) (n : Nat) (t : S) :=
  Flow.VM.Trace (expansion m) (Flow.VM.start (ticks m n) s) (Flow.VM.start (.done ()) t)

variable {m : Processor S J} {s t u : S} {n k : Nat}

theorem tick_iff : Runs (machine m) (tick m) s () t ↔ m.fifo.step s = some t := by
  rw [tick,Runs.read_iff,Reactions.Engine.step]
  cases m.fifo.queue s with
  | nil => constructor <;> intro h <;> cases h
  | cons j js =>
    rw [Runs.write_iff,embed_iff]
    exact m.job j _ _

theorem prefix_zero : Prefix m s 0 t ↔ s = t := by
  rw [Prefix,Flow.VM.execution_iff,ticks,Runs.done_iff]
  exact ⟨And.right,fun h => ⟨rfl,h⟩⟩

theorem prefix_succ :
    Prefix m s (n+1) t ↔ ∃ mid, m.fifo.step s = some mid ∧ Prefix m mid n t := by
  rw [Prefix,Flow.VM.execution_iff,ticks,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,mid,step,more⟩
    exact ⟨mid,tick_iff.mp step,Flow.VM.execution_iff.mpr more⟩
  · rintro ⟨mid,step,more⟩
    exact ⟨(),mid,tick_iff.mpr step,Flow.VM.execution_iff.mp more⟩

theorem prefix_add : Prefix m s (n+k) t ↔ ∃ mid, Prefix m s n mid ∧ Prefix m mid k t := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_add]
    constructor
    · exact fun h => ⟨s,prefix_zero.mpr rfl,h⟩
    · rintro ⟨mid,first,more⟩
      cases prefix_zero.mp first
      exact more
  | succ n ih =>
    rw [Nat.succ_add,prefix_succ]
    constructor
    · rintro ⟨h,step,next⟩
      obtain ⟨mid,left,right⟩ := ih.mp next
      exact ⟨mid,prefix_succ.mpr ⟨h,step,left⟩,right⟩
    · rintro ⟨mid,left,right⟩
      obtain ⟨h,step,next⟩ := prefix_succ.mp left
      exact ⟨h,step,ih.mpr ⟨mid,next,right⟩⟩

theorem Prefix.suffix {jobs : List J} (cut : Prefix m s n t)
    (ran : Reactions.Runs m.fifo s jobs u) :
    n ≤ jobs.length ∧ Reactions.Runs m.fifo t (jobs.drop n) u := by
  induction n generalizing s jobs with
  | zero =>
    cases prefix_zero.mp cut
    exact ⟨Nat.zero_le _,ran⟩
  | succ n ih =>
    obtain ⟨mid,step,next⟩ := prefix_succ.mp cut
    cases ran with
    | idle empty => rw [Reactions.Engine.step,empty] at step; cases step
    | @next _ state _ j tail jobs head job more =>
      rw [Reactions.Engine.step,head] at step
      change m.fifo.handle _ j = some mid at step
      cases Option.some.inj (step.symm.trans job)
      obtain ⟨le,rest⟩ := ih next more
      exact ⟨Nat.succ_le_succ le,rest⟩

theorem splittable {jobs : List J} (ran : Reactions.Runs m.fifo s jobs u) :
    (∃ t, Prefix m s n t) ↔ n ≤ jobs.length := by
  constructor
  · rintro ⟨_,cut⟩
    exact (cut.suffix ran).1
  · induction n generalizing s jobs with
    | zero => exact fun _ => ⟨s,prefix_zero.mpr rfl⟩
    | succ n ih =>
      intro le
      cases ran with
      | idle => exact False.elim (Nat.not_succ_le_zero n le)
      | @next _ state _ j _ _ head job more =>
        obtain ⟨t,cut⟩ := ih more (Nat.le_of_succ_le_succ le)
        refine ⟨t,prefix_succ.mpr ⟨state,?_,cut⟩⟩
        rw [Reactions.Engine.step,head]
        exact job

end JsProof.Test262.LinearJobs
