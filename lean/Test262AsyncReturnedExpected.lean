import Test262AsyncReturnedTotal

/-!
Factory resolution and a full FIFO execution give a unique post-state for every admitted input. The short check is equivalent to a complete verdict in this operational semantics, including the rejection route.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values
open PromiseMethod (Job)

def Program.route (p : Program) := make p.head.hidden p.closure p.expected p.count
def Program.value (p : Program) := p.code.result p.arg
def Program.decision (p : Program) := p.route.judge (.scalar p.value) 1

def Program.jobs (p : Program) : List Job :=
  if p.head.allowed p.bound then history p.head.hidden p.value p.decision else rejected

def Program.Post (p : Program) (s : State) : Prop :=
  if p.head.allowed p.bound then Delivery s p.value p.head.hidden p.decision else Denied s

def Program.Execution (p : Program) (client : Client) (js : List Job) (s : State) : Prop :=
  p.factory = some client ∧ client.Execution js s

theorem Program.total (p : Program) :
    ∃ s, p.Execution p.selected p.jobs s ∧ p.Post s := by
  unfold Execution jobs Post
  cases ok : p.head.allowed p.bound with
  | true =>
    have eq : p.selected = p.route := by rw [selected,ok]; rfl
    rw [eq]
    exact ⟨_,⟨eq ▸ p.created,exact_history _ _ _ _ p.value p.returned⟩,terminal ..⟩
  | false =>
    have eq : p.selected = ⟨.denied,p.expected,p.count⟩ := by rw [selected,ok]; rfl
    rw [eq]
    exact ⟨_,⟨eq ▸ p.created,wrong_brand ..⟩,denied⟩

theorem Program.time (p : Program) : p.jobs.length = p.selected.seed.time := by
  unfold jobs selected
  cases p.head.allowed p.bound with
  | false => rfl
  | true => exact history_length p.head.hidden p.closure p.value p.decision

theorem Program.postcondition {p : Program} {c : Client} {js : List Job} {s : State}
    (run : p.Execution c js s) :
    c = p.selected ∧ js = p.jobs ∧ p.Post s := by
  obtain ⟨t,exec,post⟩ := p.total
  have eq := Option.some.inj (run.1.symm.trans p.created)
  cases eq
  obtain ⟨tr,done⟩ := Client.unique run.2 exec.2
  exact ⟨rfl,tr,done.symm ▸ post⟩

theorem Program.budget (p : Program) (fuel : Nat) :
    (∃ t, p.selected.engine.run p.selected.seed.ready fuel = some t) ↔
      p.selected.seed.time ≤ fuel := by
  obtain ⟨s,run,_⟩ := p.total
  rw [← p.time]
  exact run.2.budget fuel

def Program.Passes (p : Program) :=
  ∃ c js s, p.Execution c js s ∧ s.world.verdict = .complete

def Program.check (p : Program) :=
  p.head.allowed p.bound && decide (p.decision = .passed)

theorem Program.verdict {p : Program} {s : State} (post : p.Post s) :
    p.check = true ↔ s.world.verdict = .complete := by
  unfold Post at post
  unfold check
  cases h : p.head.allowed p.bound with
  | false =>
    rw [h] at post
    have bad : Denied s := post
    rw [bad.status,Bool.false_and]
    decide
  | true =>
    rw [h] at post
    have delivery : Delivery s p.value p.head.hidden p.decision := post
    rw [delivery.status]
    cases p.decision <;> decide

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes := by
  constructor
  · intro h
    obtain ⟨s,run,post⟩ := p.total
    exact ⟨_,_,_,run,(verdict post).mp h⟩
  · rintro ⟨_,_,_,run,status⟩
    exact (verdict (postcondition run).2.2).mpr status

end JsProof.Test262.AsyncReturned
