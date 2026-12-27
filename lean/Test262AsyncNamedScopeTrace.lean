import Test262AsyncNamedScopeRun

/-!
Exact-cost executions. Every successful trace ends in an empty queue, a fulfilled completion reaction and no outstanding rejected promise. There is no successful continuation from a halted configuration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNamedScope
def Quiescent (m : Machine) : Prop :=
  m.world.queue = [] ∧ m.world.unhandled = [] ∧
    m.world.lookup 2 = some (.settled (.fulfilled undef))

inductive Execution (generator catchError : Bool) (report : Report) :
    Nat → Machine → Machine → Prop where
  | halt {m} : Quiescent m → Execution generator catchError report 0 m m
  | job {m m' last n} : step generator catchError report m = some m' →
      Execution generator catchError report n m' last →
      Execution generator catchError report (n+1) m last

theorem Execution.complete {g c r n m last} (h : Execution g c r n m last) :
    Quiescent last := by
  induction h with
  | halt ok => exact ok
  | job _ _ ih => exact ih

theorem Execution.no_unhandled {g c r n m last} (h : Execution g c r n m last) :
    m.world.unhandled = [] := by
  cases h with
  | halt ok => exact ok.2.1
  | job ran _ =>
    rw [step] at ran
    cases eq : m.world.unhandled with
    | nil => rfl
    | cons v vs => rw [eq] at ran; cases ran

theorem stopped {g c r m seen} (h : trace g c r 0 m = some seen) :
    Quiescent m ∧ m.events = seen := by
  rw [trace] at h
  cases jobs : m.world.queue with
  | cons x xs => rw [jobs] at h; cases h
  | nil =>
    rw [jobs] at h
    cases failures : m.world.unhandled with
    | cons x xs => rw [failures] at h; cases h
    | nil =>
      rw [failures] at h
      cases reply : m.world.lookup 2 with
      | none => rw [reply] at h; cases h
      | some p =>
        cases p with
        | pending => rw [reply] at h; cases h
        | settled answer =>
          cases answer with
          | rejected => rw [reply] at h; cases h
          | fulfilled v =>
            rw [reply] at h
            change (guard (decide (v = undef) = true) >>= fun _ => some m.events) = _ at h
            cases test : decide (v = undef) with
            | false => rw [test] at h; cases h
            | true =>
              rw [test] at h
              cases h
              rw [of_decide_eq_true test] at reply
              exact ⟨⟨jobs,failures,reply⟩,rfl⟩

theorem trace_iff {g c r n m seen} :
    trace g c r n m = some seen ↔ ∃ last, Execution g c r n m last ∧ last.events = seen := by
  constructor
  · induction n generalizing m with
    | zero =>
      intro h
      obtain ⟨ok,events⟩ := stopped h
      exact ⟨_,.halt ok,events⟩
    | succ n ih =>
      intro h
      rw [trace] at h
      cases ran : step g c r m with
      | none => rw [ran] at h; cases h
      | some m' =>
        rw [ran] at h
        obtain ⟨last,execution,events⟩ := ih (m := m') h
        exact ⟨last,.job ran execution,events⟩
  · rintro ⟨last,h,rfl⟩
    induction h with
    | halt ok =>
      rw [trace,ok.1,ok.2.1,ok.2.2]
      rfl
    | job ran _ ih =>
      rw [trace,ran]
      exact ih

theorem Execution.unique_cost {g c r n m last} (h : Execution g c r n m last)
    {k t} (other : Execution g c r k m t) : n = k ∧ last = t := by
  induction h generalizing k t with
  | halt ok =>
    cases other with
    | halt => exact ⟨rfl,rfl⟩
    | job ran _ => rw [step,ok.1,ok.2.1] at ran; cases ran
  | job ran _ ih =>
    cases other with
    | halt ok => rw [step,ok.1,ok.2.1] at ran; cases ran
    | job b next =>
      rw [ran] at b
      cases b
      obtain ⟨eq,same⟩ := ih next
      exact ⟨congrArg Nat.succ eq,same⟩

end JsProof.Test262.AsyncNamedScope
