import Test262AsyncGeneratorGetterSuccess

/-!
The first assertions in the completed form run before submission. A mismatch there rejects an unobserved listener and leaves the accessor untouched. All other paths reach the getter, with two, four or seven jobs to quiescence. This proof covers every admitted scalar, message and Boolean expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open PromiseMethod (Job)

def Position.way : Position → Way
  | .unopened => .unopened
  | .completed _ => .completed
  | .yielding skip v last => .yielding skip v last

def Program.route (p : Program) := Route.mk p.source p.position.way p.message

def Program.eligible (p : Program) : Bool :=
  match p.position with
  | .completed x => passes (firstOutput.tests x)
  | _ => true

theorem Program.submitted {p : Program} (h : p.eligible = true) : p.route.program = p := by
  obtain ⟨src,position,msg⟩ := p
  cases position with
  | unopened | yielding => rfl
  | completed x =>
    have eq := (initial_ok x).mp h
    cases eq
    rfl

def Program.check (p : Program) := p.eligible && passes p.route.tests

def Program.jobs (p : Program) := if p.eligible then p.route.jobs else [wake,woke]

def Program.Post (p : Program) (t : State) : Prop :=
  if p.eligible then Delivery p.route (passes p.route.tests) t else
    t.world.verdict = .unhandled ∧ t.client.heap = installed ∧
    t.world.tasks.unhandled = [3] ∧ t.world.host.reports = []

theorem Program.total (p : Program) : ∃ t, p.Execution p.jobs t ∧ p.Post t := by
  unfold jobs Post
  cases ok : p.eligible with
  | true =>
    have run := p.route.runs
    rw [submitted ok] at run
    exact ⟨_,run,p.route.delivery _⟩
  | false =>
    obtain ⟨src,position,msg⟩ := p
    cases position with
    | unopened | yielding => cases ok
    | completed x => exact ⟨_,denied_run src x msg ok⟩

theorem Program.Execution.post {p : Program} {js : List Job} {t : State}
    (run : p.Execution js t) : js = p.jobs ∧ p.Post t := by
  obtain ⟨_,other,post⟩ := p.total
  obtain ⟨eq,rfl⟩ := run.unique other
  exact ⟨eq,post⟩

def Program.cost (p : Program) : Nat :=
  match p.position with
  | .unopened => 2
  | .completed _ => if p.eligible then 4 else 2
  | .yielding .. => 7

theorem Program.count (p : Program) : p.jobs.length = p.cost := by
  obtain ⟨src,position,msg⟩ := p
  cases position with
  | unopened | yielding => rfl
  | completed x =>
    unfold jobs cost
    cases (Program.mk src (.completed x) msg).eligible <;> rfl

theorem Program.budget (p : Program) (n : Nat) :
    (∃ t, p.run n = some t) ↔ p.cost ≤ n := by
  obtain ⟨_,⟨s,start,run⟩,_⟩ := p.total
  rw [← p.count]
  unfold Program.run
  rw [start]
  exact run.budget n

theorem Program.verdict {p : Program} {t : State} (post : p.Post t) :
    p.check = true ↔ t.world.verdict = .complete := by
  unfold Post at post
  unfold check
  cases ok : p.eligible with
  | false =>
    rw [ok,ite_eq_right (by decide)] at post
    rw [post.1,Bool.false_and]
    decide
  | true =>
    rw [ok,ite_eq_left rfl] at post
    rw [post.status]
    cases passes p.route.tests <;> decide

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes := by
  constructor
  · intro h
    obtain ⟨_,run,post⟩ := p.total
    exact ⟨_,_,run,(verdict post).mp h⟩
  · rintro ⟨_,_,run,status⟩
    exact (verdict run.post.2).mpr status

theorem Program.refuted {p : Program} (bad : p.check = false) : ¬ p.Passes := by
  intro ok
  exact Bool.false_ne_true (bad.symm.trans (p.check_iff.mpr ok))

end JsProof.Test262.AsyncGeneratorGetter
