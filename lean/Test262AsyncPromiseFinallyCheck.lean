import Test262AsyncPromiseFinallyCall

/-!
The patched then method observes native functions before delegating. Invalid arguments give no execution. A failed assertion aborts the wrapper and becomes a rejected promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open Async (Outcome)
open PromiseMethod (World Segment)

def select {α : Type} : List α → Nat → Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,i+1 => select xs i

def Generated.descriptors (fn : Generated) (e : Expected) : List Bool :=
  [fn.arity == e.length,fn.name == e.name]

def Generated.newChecks (fn : Generated) : List Bool :=
  [!helper fn,construct (.generated fn) (.generated fn) == .typeError]

def checks (f : File) (s : State) (c : Call) : Option (List Bool) := do
  if !c.exposed then return []
  match f with
  | .count .. | .reuse .. => return []
  | .resolving _ reject e =>
    let fn ← c.get reject
    return fn.newChecks ++ fn.descriptors e
  | .thunk reject table first second =>
    let pos := s.publicCalls.length
    let expected ← select table pos
    let resolve ← c.get false
    let fields := resolve.descriptors expected
    let actual := c.route.arguments.length
    let called := decide (resolve.invoke = some (Async.outcome reject original))
    if !reject then
      return resolve.newChecks ++ fields ++ (if pos == 0 then [called] else [])
    if pos == 0 then return fields ++ [called,actual == first]
    let rejector ← c.get true
    return fields ++ rejector.newChecks ++ [actual == second]

-- The override can throw. Retain all checks through the first failure
-- and reserve its Test262Error before rejecting the relevant capability.
def verify (w : World) : List Bool → Outcome × World
  | [] => (Async.unitResult,w)
  | true :: rest => verify (w.check true) rest
  | false :: _ => PromiseMethod.failed w

theorem verify_segment (w : World) (xs : List Bool) :
    Segment w (verify w xs).2 := by
  induction xs generalizing w with
  | nil => exact .refl _
  | cons x xs ih =>
    cases x with
    | true => exact (Segment.check _ true).trans (ih _)
    | false => exact (Segment.check _ false).trans (Segment.object _)

theorem verify_iff (w : World) (xs : List Bool) :
    (verify w xs).1 = Async.unitResult ↔ ∀ x ∈ xs, x = true := by
  induction xs generalizing w with
  | nil =>
    exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons x xs ih =>
    cases x with
    | false =>
      constructor
      · intro h; cases h
      · intro h; cases h false (.head _)
    | true =>
      rw [verify,ih]
      constructor
      · intro h x hx
        cases hx with
        | head => rfl
        | tail _ hx => exact h x hx
      · intro h x hx; exact h x (.tail _ hx)

theorem verify_error (w : World) (xs : List Bool) (bad : false ∈ xs) :
    (verify w xs).1 = .rejected (.testError w.nextObject) ∧
    (verify w xs).2.host.checks = false := by
  induction xs generalizing w with
  | nil => cases bad
  | cons x xs ih =>
    cases x with
    | true =>
      cases bad with
      | tail _ bad => exact ih _ bad
    | false => exact ⟨rfl,by change (w.host.checks && false) = false; cases w.host.checks <;> rfl⟩

end JsProof.Test262.AsyncPromiseFinally
