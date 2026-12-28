import Test262AsyncYieldFlowResumeRules

/-!
Each observer inspects the reply at its own request index.
The reaction checks the delivered iterator-result identity before
forwarding success or an assertion failure to the derived promise.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldFlow
open Async (Outcome unitResult)

inductive Observe (s : Log) (i : Nat) (c : Client) : Async.Value → Log → Ops → Prop
  | matchReply {r} : s.observed.length = i → replyAt i s.delivered = some r → c.expect.agrees r = true →
      Observe s i c (result i) {s with observed := s.observed ++ [r]}
        [.settle (request i+1) (.fulfilled undef)]
  | mismatch {r} : s.observed.length = i → replyAt i s.delivered = some r → c.expect.agrees r = false →
      Observe s i c (result i) {s with observed := s.observed ++ [r]}
        [.settle (request i+1) (.rejected (.testError i))]

theorem observe_iff {s i c v t ops} : inspect s i c v = some (t,ops) ↔ Observe s i c v t ops := by
  constructor
  · intro h
    obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
    obtain ⟨r,slot,h⟩ := AsyncEdge.bind_some h
    obtain ⟨same,n⟩ := (Bool.and_eq_true _ _).mp (AsyncEdge.guard_true ok)
    rw [of_decide_eq_true same]
    dsimp only at h
    cases eq : c.expect.agrees r <;> rw [eq] at h <;> cases h
    · exact .mismatch (Nat.eq_of_beq_eq_true n) slot eq
    · exact .matchReply (Nat.eq_of_beq_eq_true n) slot eq
  · intro h
    cases h with
    | matchReply n slot eq | mismatch n slot eq =>
      rw [inspect,AsyncEdge.allowed (by
        rw [Bool.and_eq_true,n]
        exact ⟨decide_eq_true rfl,Nat.beq_refl _⟩),slot]
      dsimp only [bind,Option.bind]
      rw [eq]
      rfl

inductive Message : Bool → Outcome → List Async.Value → Prop
  | wait {v} : Message false (.fulfilled v) []
  | done {v} : Message true (.fulfilled v) [v]
  | failure {last e} : Message last (.rejected e) [e]

theorem notified (i : Nat) (last : Bool) (r : Outcome) : Message last r (notification i last r) := by
  cases r with
  | fulfilled => cases last; exact .wait; exact .done
  | rejected => exact .failure

theorem message_unique {last r xs} (h : Message last r xs) (i : Nat) : notification i last r = xs := by
  cases h <;> rfl

inductive Dispatch (f : Nat) (s : Log) : Job → Log → Ops → Prop
  | thenCall {id v} : Dispatch f s (.assimilate id v,.fulfilled undef)
      s [.settle id (.fulfilled v)]
  | resume {a v t ops} : Resume f s a v t ops → Dispatch f s (.resume a,.fulfilled v) t ops
  | inspect {i c v t ops} : Observe s i c v t ops → Dispatch f s (.inspect i c,.fulfilled v) t ops
  | notify {i last r xs} : Message last r xs →
      Dispatch f s (.notify i last,r) {s with done := s.done ++ xs}
        [.settle (request i+2) (.fulfilled undef)]

theorem dispatch_iff {f s j t ops} : dispatch f s j = some (t,ops) ↔ Dispatch f s j t ops := by
  constructor
  · intro h
    obtain ⟨tag,r⟩ := j
    cases tag with
    | assimilate =>
      cases r with
      | rejected => cases h
      | fulfilled v =>
        cases v with
        | scalar x => cases x <;> cases h; exact .thenCall
        | _ => cases h
    | resume =>
      cases r with
      | fulfilled => exact .resume (resume_iff.mp h)
      | rejected => cases h
    | inspect =>
      cases r with
      | fulfilled => exact .inspect (observe_iff.mp h)
      | rejected => cases h
    | notify i last =>
      rw [dispatch] at h
      cases h
      exact .notify (notified i last r)
  · intro h
    cases h with
    | thenCall => rfl
    | resume step => exact resume_iff.mpr step
    | inspect step => exact observe_iff.mpr step
    | notify ok => rw [dispatch,message_unique ok]

end JsProof.Test262.AsyncYieldFlow
