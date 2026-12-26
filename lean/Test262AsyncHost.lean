
import Test262AsyncExec

/-!
The Test262 host observes a normal script, a fully drained promise queue,
no outstanding rejection report, and exactly one successful $DONE.
doneprintHandle.js uses the truthiness of its argument. This profile
also declines success after any failed assertion, even one later caught.
An unsupported operation or a shortage of evaluator fuel is outer none.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async

inductive Quiesces : Runtime → Runtime → Prop where
  | idle {s} : s.promises.queue = [] → Quiesces s s
  | next {s t u j js} : s.promises.queue = j :: js →
      runJob s.dropHead j = some t → Quiesces t u → Quiesces s u

theorem step_fifo {s : Runtime} {j js} (q : s.promises.queue = j :: js) :
    step s = runJob s.dropHead j ∧ s.dropHead.promises.queue = js := by
  unfold step
  rw [q]
  exact ⟨rfl, by change s.promises.queue.tail = js; rw [q]; rfl⟩

theorem drain_idle {s : Runtime} (q : s.promises.queue = []) (n : Nat) :
    drain s n = some s := by
  cases n <;> rw [drain, q] <;> rfl

theorem drain_next {s : Runtime} {j js} (q : s.promises.queue = j :: js) (n : Nat) :
    drain s (n+1) = (runJob s.dropHead j >>= fun t => drain t n) := by
  rw [drain, q, (step_fifo q).1]
  rfl

theorem drain_sound {s u : Runtime} {n : Nat} (h : drain s n = some u) :
    Quiesces s u := by
  induction n generalizing s with
  | zero =>
    cases q : s.promises.queue with
    | nil => rw [drain_idle q] at h; cases h; exact .idle q
    | cons j js => rw [drain,q] at h; cases h
  | succ n ih =>
    cases q : s.promises.queue with
    | nil => rw [drain_idle q] at h; cases h; exact .idle q
    | cons j js =>
      rw [drain_next q] at h
      cases job : runJob s.dropHead j with
      | none => rw [job] at h; cases h
      | some t => rw [job] at h; exact .next q job (ih h)

theorem Quiesces.replay {s u : Runtime} (h : Quiesces s u) :
    ∃ n, ∀ extra, drain s (n+extra) = some u := by
  induction h with
  | idle q => exact ⟨0,fun _ => drain_idle q _⟩
  | next q job _ ih =>
    obtain ⟨n,replay⟩ := ih
    refine ⟨n+1,fun extra => ?_⟩
    rw [Nat.succ_add,drain_next q,job]
    exact replay extra

theorem Quiesces.deterministic {s u v : Runtime} (a : Quiesces s u)
    (b : Quiesces s v) : u = v := by
  obtain ⟨n,x⟩ := a.replay
  obtain ⟨m,y⟩ := b.replay
  exact Option.some.inj ((x m).symm.trans (by rw [Nat.add_comm]; exact y n))

theorem Quiesces.empty {s u : Runtime} (h : Quiesces s u) :
    u.promises.queue = [] := by
  induction h with
  | idle q => exact q
  | next _ _ _ ih => exact ih

inductive Verdict where
  | complete | abrupt | active | missing | duplicate | failure | unhandled | assertion
  deriving Repr, DecidableEq

def verdict (m : Main) (s : Runtime) : Verdict :=
  if m ≠ .normal then .abrupt
  else if !s.promises.queue.isEmpty then .active
  else if !s.promises.unhandled.isEmpty then .unhandled
  else if !s.checks then .assertion
  else match s.reports with
    | [] => .missing
    | [v] => if v.truth then .failure else .complete
    | _ :: _ :: _ => .duplicate

def Accepted (m : Main) (s : Runtime) : Prop :=
  m = .normal ∧ s.promises.queue = [] ∧ s.promises.unhandled = [] ∧ s.checks = true ∧
  ∃ v, s.reports = [v] ∧ v.truth = false

theorem verdict_iff (m : Main) (s : Runtime) :
    verdict m s = .complete ↔ Accepted m s := by
  constructor
  · intro h
    unfold verdict at h
    by_cases main : m = .normal
    · rw [main] at h
      cases q : s.promises.queue with
      | cons j js => rw [q] at h; cases h
      | nil =>
        rw [q] at h
        cases u : s.promises.unhandled with
        | cons id ids => rw [u] at h; cases h
        | nil =>
          rw [u] at h
          cases c : s.checks with
          | false => rw [c] at h; cases h
          | true =>
            rw [c] at h
            cases r : s.reports with
            | nil => rw [r] at h; cases h
            | cons x xs =>
              rw [r] at h
              cases xs with
              | cons y ys => cases h
              | nil =>
                change (if x.truth then Verdict.failure else .complete) = .complete at h
                cases tx : x.truth with
                | true => rw [tx] at h; cases h
                | false => exact ⟨main,q,u,c,x,r,tx⟩
    · rw [ite_eq_left main] at h; cases h
  · rintro ⟨main,q,u,c,x,r,tx⟩
    unfold verdict
    rw [main,q,u,c,r]
    change (if x.truth then Verdict.failure else .complete) = .complete
    rw [tx]
    rfl

theorem Accepted.one_done {m s} (ok : Accepted m s) :
    s.reports.length = 1 := by
  obtain ⟨v,r,_⟩ := ok.2.2.2.2
  rw [r]
  rfl

theorem Accepted.no_late_failure {m s} (ok : Accepted m s) :
    ∀ extra, drain s extra = some s := fun _ => drain_idle ok.2.1 _

def Executes (p : Program) (m : Main) (s : Runtime) : Prop :=
  ∃ t, scriptRun {} p.statements = some (m,t) ∧ Quiesces t s

theorem Executes.deterministic {p m s m' s'} (h : Executes p m s)
    (h' : Executes p m' s') : m = m' ∧ s = s' := by
  obtain ⟨t,r,q⟩ := h
  obtain ⟨u,r',q'⟩ := h'
  rw [r] at r'
  cases r'
  exact ⟨rfl,q.deterministic q'⟩

def Program.checkWithin (p : Program) (budget : Nat) : Bool :=
  match p.run budget with
  | some (m,s) => decide (verdict m s = .complete)
  | none => false

def Program.check (p : Program) : Bool := p.checkWithin 128

def Program.Passes (p : Program) : Prop := ∃ m s, Executes p m s ∧ Accepted m s

theorem Program.run_sound {p : Program} {n m s} (h : p.run n = some (m,s)) :
    Executes p m s := by
  unfold run at h
  cases sr : scriptRun {} p.statements with
  | none => rw [sr] at h; cases h
  | some pair =>
    obtain ⟨a,t⟩ := pair
    rw [sr] at h
    change (drain t n >>= fun u => some (a,u)) = _ at h
    cases dr : drain t n with
    | none => rw [dr] at h; cases h
    | some u => rw [dr] at h; cases h; exact ⟨t,sr,drain_sound dr⟩

theorem Program.checked {p : Program} {n} (h : p.checkWithin n = true) : p.Passes := by
  unfold checkWithin at h
  cases run : p.run n with
  | none => rw [run] at h; cases h
  | some pair =>
    obtain ⟨m,s⟩ := pair
    rw [run] at h
    exact ⟨m,s,run_sound run,(verdict_iff _ _).mp (of_decide_eq_true h)⟩

theorem Program.adequate (p : Program) : p.Passes ↔ ∃ n, p.checkWithin n = true := by
  constructor
  · rintro ⟨m,s,⟨t,sr,q⟩,ok⟩
    obtain ⟨n,replay⟩ := q.replay
    have run : p.run (n+0) = some (m,s) := by
      unfold Program.run
      rw [sr]
      change (drain t (n+0) >>= fun u => some (m,u)) = _
      rw [replay]
      rfl
    refine ⟨n+0,?_⟩
    rw [checkWithin,run]
    exact decide_eq_true ((verdict_iff _ _).mpr ok)
  · rintro ⟨_,h⟩; exact checked h

theorem Program.refute {p : Program} {n m s} (run : p.run n = some (m,s))
    (bad : verdict m s ≠ .complete) : ¬ p.Passes := by
  rintro ⟨a,t,exec,ok⟩
  obtain ⟨rfl,rfl⟩ := (run_sound run).deterministic exec
  exact bad ((verdict_iff _ _).mpr ok)

end JsProof.Test262.Async
