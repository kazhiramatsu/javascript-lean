import Test262AsyncConstructReplyRules

/-!
For an early error, a rejection must carry an error whose prototype
chain reaches the SyntaxError prototype in this realm. An unexpected
fulfillment and a different kind of rejection fail the child promise.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncConstruct
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

def SyntaxReason : Response → Prop
  | .reject (.object id) => GeneratorMeta.Chain errors.heap 1 id 3 true
  | _ => False

def accepted : Response → Bool
  | .item .. => false
  | .reject e => syntaxInstance e

theorem accepted_iff {r} : accepted r = true ↔ SyntaxReason r := by
  cases r with
  | item =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | reject e =>
    cases e with
    | object id =>
      change (GeneratorMeta.ancestor errors.heap 1 id 3).getD false = true ↔
        GeneratorMeta.Chain errors.heap 1 id 3 true
      rw [← GeneratorMeta.ancestor_iff]
      cases GeneratorMeta.ancestor errors.heap 1 id 3 with
      | none =>
        constructor <;> intro h <;> cases h
      | some b =>
        cases b <;> constructor <;> intro h <;> cases h <;> rfl
    | _ => constructor <;> intro h <;> cases h

inductive Rejection (s : Actor) (out : Outcome) : List Op → Prop
  | valid {r} : Delivered s 0 out r → SyntaxReason r →
      Rejection s out [.settle 1 unitResult]
  | invalid {r} : Delivered s 0 out r → ¬ SyntaxReason r →
      Rejection s out [.settle 1 (.rejected (.testError 1))]

theorem rejection_iff {s out t ops} : rejectCheck s out = some (t,ops) ↔
    t = s ∧ Rejection s out ops := by
  constructor
  · intro h
    rw [rejectCheck] at h
    obtain ⟨r,d,h⟩ := AsyncEdge.bind_some h
    have sent := deliver_iff.mp d
    change some (s,[AsyncEdge.Op.settle 1 (if accepted r then unitResult else
      .rejected (.testError 1))]) = some (t,ops) at h
    cases ok : accepted r with
    | true =>
      rw [ok] at h
      cases h
      exact ⟨rfl,.valid sent (accepted_iff.mp ok)⟩
    | false =>
      rw [ok] at h
      cases h
      exact ⟨rfl,.invalid sent (by
        intro good
        rw [accepted_iff.mpr good] at ok
        cases ok)⟩
  · rintro ⟨rfl,h⟩
    cases h with
    | @valid r d ok =>
      rw [rejectCheck,deliver_iff.mpr d]
      change some (t,[AsyncEdge.Op.settle 1 (if accepted r then unitResult else
        .rejected (.testError 1))]) = _
      rw [ite_eq_left (accepted_iff.mpr ok)]
    | @invalid r d bad =>
      rw [rejectCheck,deliver_iff.mpr d]
      change some (t,[AsyncEdge.Op.settle 1 (if accepted r then unitResult else
        .rejected (.testError 1))]) = _
      rw [ite_eq_right (fun h => bad (accepted_iff.mp h))]

abbrev Job := Async.Job Task

inductive Dispatch (s : Actor) : Program → Job → Actor → List Op → Prop
  | produce {p out t ops} : Yield s out t ops → Dispatch s p (.yieldValue,out) t ops
  | compare {c id dst out t ops} : Compare c s id dst out t ops →
      Dispatch s (.invoke c) (.compare id dst,out) t ops
  | reject {p out ops} : Rejection s out ops → Dispatch s p (.rejection,out) s ops
  | forward {p v} : Dispatch s p (.forward,.fulfilled v) s [.settle 3 (.fulfilled v)]
  | forwardFailure {p e} : Dispatch s p (.forward,.rejected e)
      {s with reports := s.reports ++ [e]} [.settle 3 unitResult]
  | fulfilled {p dst v} : Dispatch s p (.report dst,.fulfilled v)
      {s with reports := s.reports ++ [v]} [.settle dst unitResult]
  | rejected {p dst e} : Dispatch s p (.report dst,.rejected e)
      {s with reports := s.reports ++ [e]} [.settle dst unitResult]

theorem dispatch_iff {p s j t ops} : dispatch p s j = some (t,ops) ↔ Dispatch s p j t ops := by
  constructor
  · intro h
    obtain ⟨task,out⟩ := j
    cases task with
    | yieldValue => exact .produce (yield_iff.mp h)
    | compare =>
      cases p with
      | early => cases h
      | invoke => exact .compare (compare_iff.mp h)
    | rejection =>
      obtain ⟨rfl,step⟩ := rejection_iff.mp h
      exact .reject step
    | forward =>
      cases out <;> cases h
      · exact .forward
      · exact .forwardFailure
    | report =>
      cases out <;> cases h
      · exact .fulfilled
      · exact .rejected
  · intro h
    cases h with
    | produce d => exact yield_iff.mpr d
    | compare d => exact compare_iff.mpr d
    | reject d => exact rejection_iff.mpr ⟨rfl,d⟩
    | _ => rfl

end JsProof.Test262.AsyncConstruct
