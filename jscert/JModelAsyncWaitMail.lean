import JModelAsyncWaitWake
import Test262AtomicAgent

/-!
A single visible mailbox event must respect the prior announcement,
worker lifetime and the two FIFO heads. Failed polls are permitted
only while the worker still has an unsent report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitMail
open Test262 Test262.AtomicAgent
open Flow.Linear (machine Code)
variable {s t : Mail} {e : AtomicAgent.Event} {es : List AtomicAgent.Event}

def whenReady (test : Prop) [Decidable test] (t : Mail) : Option Mail :=
  if test then some t else none

theorem ready {test : Prop} [Decidable test] : whenReady test s = some t ↔ test ∧ s = t := by
  rw [whenReady]
  by_cases h : test
  · rw [ite_eq_left h,Option.some.injEq,and_iff_right h]
  · exact ⟨fun bad => (by rw [ite_eq_right h] at bad; cases bad),fun eq => False.elim (h eq.1)⟩

def step (s : Mail) : AtomicAgent.Event → Option Mail
  | .load false => whenReady (s.observed = false ∧ s.active = false) s
  | .announce => whenReady (s.active = false) {s with active := true}
  | .load true => whenReady (s.observed = false ∧ s.active = true) {s with observed := true}
  | .send x => whenReady (s.active = true ∧ s.left = false ∧ s.future = x :: s.future.tail)
      {s with future := s.future.tail, buffered := s.buffered ++ [x]}
  | .poll => whenReady (s.observed = true ∧ s.buffered = [] ∧ s.future ≠ []) s
  | .read x => whenReady (s.observed = true ∧ s.buffered = x :: s.buffered.tail)
      {s with buffered := s.buffered.tail, received := s.received ++ [x]}
  | .leave => whenReady (s.active = true ∧ s.left = false ∧ s.future = []) {s with left := true}

theorem step_iff : step s e = some t ↔ AtomicAgent.Step s e t := by
  constructor
  · intro ran
    cases e with
    | load x =>
      cases x
      · obtain ⟨⟨before,idle⟩,rfl⟩ := ready.mp ran
        exact .spin before idle
      · obtain ⟨⟨before,active⟩,rfl⟩ := ready.mp ran
        exact .see before active
    | announce =>
      obtain ⟨idle,rfl⟩ := ready.mp ran
      exact .announce idle
    | send =>
      obtain ⟨⟨active,live,head⟩,rfl⟩ := ready.mp ran
      exact .send active live head
    | poll =>
      obtain ⟨⟨seen,empty,more⟩,rfl⟩ := ready.mp ran
      exact .miss seen empty more
    | read =>
      obtain ⟨⟨seen,head⟩,rfl⟩ := ready.mp ran
      exact .take seen head
    | leave =>
      obtain ⟨⟨active,live,empty⟩,rfl⟩ := ready.mp ran
      exact .leave active live empty
  · intro h
    cases h with
    | spin before idle => exact ready.mpr ⟨⟨before,idle⟩,rfl⟩
    | announce idle => exact ready.mpr ⟨idle,rfl⟩
    | see before active => exact ready.mpr ⟨⟨before,active⟩,rfl⟩
    | miss seen empty more => exact ready.mpr ⟨⟨seen,empty,more⟩,rfl⟩
    | leave active live empty => exact ready.mpr ⟨⟨active,live,empty⟩,rfl⟩
    | send active live head =>
      rw [step,ready,head]
      exact ⟨⟨active,live,rfl⟩,rfl⟩
    | take seen head =>
      rw [step,ready,head]
      exact ⟨⟨seen,rfl⟩,rfl⟩

def walk (es : List AtomicAgent.Event) : Code Mail Unit :=
  Flow.Series.compile (fun e => SourceQueue.update fun s => step s e) es

theorem walk_iff : Flow.Runs machine (walk es) s () t ↔ Steps s es t := by
  induction es generalizing s with
  | nil =>
    rw [walk,Flow.Series.empty]
    exact ⟨fun eq => (by cases eq; exact .done),fun run => by cases run; rfl⟩
  | cons e es ih =>
    rw [walk,Flow.Series.cons]
    constructor
    · rintro ⟨u,one,more⟩
      exact .cons (step_iff.mp (SourceQueue.update_iff.mp one)) (ih.mp more)
    · intro h
      cases h with
      | cons one more => exact ⟨_,SourceQueue.update_iff.mpr (step_iff.mpr one),ih.mpr more⟩

end JsProof.JSCert.Registered.AsyncWaitMail
