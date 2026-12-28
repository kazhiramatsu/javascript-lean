import Test262AsyncGeneratorQueueSubmission

/-!
Rules for client comparisons and terminal callbacks distinguish an unexpected fulfillment, a missing handler, and an assertion throwing after an observed result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorQueue
open Async (Outcome unitResult)

inductive Mismatch (id : Nat) (s : Trace) : Expectation → Response → Trace → Outcome → Prop
  | unobserved (v done e) : Mismatch id s (.item v done) (.reject e) s (.rejected e)
  | wrongBranch (promise actual done) : Mismatch id s (.rejection promise) (.item actual done)
      {s with reports := s.reports ++ [.object (2*id+2)]} unitResult
  | assertion (v done actual flag) : Mismatch id s (.item v done) (.item actual flag)
      s (.rejected (.testError (2*id+2)))
  | error (promise e) : Mismatch id s (.rejection promise) (.reject e)
      s (.rejected (.testError (2*id+2)))

theorem mismatch {id s want got t out} :
    failed id s want got = (t,out) ↔ Mismatch id s want got t out := by
  constructor
  · intro h
    cases want with
    | item =>
      cases got with
      | item => cases h; exact .assertion _ _ _ _
      | reject => cases h; exact .unobserved _ _ _
    | rejection =>
      cases got with
      | item => cases h; exact .wrongBranch _ _ _
      | reject => cases h; exact .error _ _
  · intro h
    cases h <;> rfl

/-- A successful comparison submits the subsequent request before
resolving the current child. An uncaught error skips that submission. -/
inductive Observe (fresh id child : Nat) (s : Trace) (cursor : Cursor)
    (l : Link) (rest : List Link) (got : Response) : Actor → Effects → Prop
  | more {actor effects} : got = l.expected.response →
      Submission fresh cursor {s with seen := s.seen ++ [got]} rest actor effects →
      Observe fresh id child s cursor l rest got actor (effects ++ [.settle child unitResult])
  | failed {bad out} : got ≠ l.expected.response →
      Mismatch id {s with seen := s.seen ++ [got]} l.expected got bad out →
      Observe fresh id child s cursor l rest got ⟨.idle cursor,{bad with checks := false}⟩
        [.settle child out]

theorem observe_iff {f id child s c l rest got a ops} :
    react f id child s c l rest got = (a,ops) ↔ Observe f id child s c l rest got a ops := by
  unfold react
  dsimp only
  constructor
  · intro h
    by_cases same : got = l.expected.response
    · rw [ite_eq_left ((Expectation.agrees_iff _ _).mpr same)] at h
      cases h
      exact .more same (submit_iff.mp rfl)
    · rw [ite_eq_right (fun ok => same ((Expectation.agrees_iff _ _).mp ok))] at h
      cases h
      exact .failed same (mismatch.mp rfl)
  · intro h
    cases h with
    | more eq pushed =>
      rw [ite_eq_left ((Expectation.agrees_iff _ _).mpr eq)]
      unfold Trace.observe
      rw [submit_iff.mpr pushed]
    | failed ne bad =>
      rw [ite_eq_right (fun ok => ne ((Expectation.agrees_iff _ _).mp ok))]
      unfold Trace.observe
      rw [mismatch.mpr bad]

inductive Terminal (s : Actor) (child : Nat) : Bool → Outcome → Actor → Effects → Prop
  | skip (v) : Terminal s child false (.fulfilled v)
      ⟨s.port,{s.log with pending := s.log.pending-1}⟩ [.settle child (.fulfilled v)]
  | success (v) : Terminal s child true (.fulfilled v)
      ⟨s.port,{s.log with pending := s.log.pending-1,reports := s.log.reports ++ [v]}⟩
      [.settle child unitResult]
  | failure (last e) : Terminal s child last (.rejected e)
      ⟨s.port,{s.log with pending := s.log.pending-1,reports := s.log.reports ++ [e]}⟩
      [.settle child unitResult]

theorem terminal_iff {s child last r a ops} :
    terminal s child last r = (a,ops) ↔ Terminal s child last r a ops := by
  constructor
  · intro h
    cases r with
    | fulfilled =>
      cases last with
      | false => cases h; exact .skip _
      | true => cases h; exact .success _
    | rejected => cases last <;> cases h <;> exact .failure _ _
  · intro h
    cases h with
    | skip | success => rfl
    | failure last => cases last <;> rfl

end JsProof.Test262.AsyncGeneratorQueue
