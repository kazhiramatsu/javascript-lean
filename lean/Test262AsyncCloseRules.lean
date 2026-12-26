
import ObjectAccess

/-!
ECMA-262 (2025), §§7.3.10 and 7.4.13.
Read return via ordinary [[Get]] with the iterator as receiver. A present
callable receives that same iterator and an empty argument list. Preserve
all effects before selecting the winning completion. A pending await
does not produce a completion even when the body was already throwing.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncClose
open Objects (ObjectId Heap Calls)

abbrev ResultValue := Objects.Completion Objects.Value
abbrev Exit := Objects.Completion Unit

def returnKey := Objects.Key.string [114,101,116,117,114,110]

inductive Step where
  | done (result : Exit)
  | awaitResult (prior : Exit) (value : Objects.Value)
  deriving Repr, DecidableEq

-- In this profile break is represented by a normal exit from the loop.
-- Both typeError and throwValue denote throw completions.
def prefer (prior : Exit) (inner : ResultValue) : Exit :=
  match prior with
  | .normal _ =>
    match inner with
    | .typeError => .typeError
    | .throwValue e => .throwValue e
    | .normal (.object _) => prior
    | .normal _ => .typeError
  | _ => prior

def Step.resume : Step → Option ResultValue → Option Exit
  | .done result, _ => some result
  | .awaitResult _ _, none => none
  | .awaitResult prior _, some result => some (prefer prior result)

def afterCall (prior : Exit) : ResultValue → Step
  | .normal v => .awaitResult prior v
  | .typeError => .done (prefer prior .typeError)
  | .throwValue e => .done (prefer prior (.throwValue e))

variable {S : Type}

def useMethod (call : Calls S) (callable : ObjectId → Bool) (receiver : ObjectId)
    (prior : Exit) (h : Heap S) : ResultValue → Step × Heap S
  | .normal (.primitive .undef) | .normal (.primitive .null) => (.done prior,h)
  | .normal (.object id) =>
    if callable id then
      let (r,t) := call id (.object receiver) [] h
      (afterCall prior r,t)
    else (.done (prefer prior .typeError),h)
  | .normal _ | .typeError => (.done (prefer prior .typeError),h)
  | .throwValue e => (.done (prefer prior (.throwValue e)),h)

def close (call : Calls S) (callable : ObjectId → Bool) (h : Heap S)
    (id : ObjectId) (prior : Exit) (fuel : Nat) : Option (Step × Heap S) := do
  let (method,t) ← Objects.get call h id returnKey (.object id) fuel
  return useMethod call callable id prior t method

theorem prefer_throw (e : Objects.Value) (inner : ResultValue) :
    prefer (.throwValue e) inner = .throwValue e := rfl

theorem prefer_type (inner : ResultValue) :
    prefer .typeError inner = .typeError := rfl

theorem prefer_object (prior : Exit) (id : Nat) :
    prefer prior (.normal (.object id)) = prior := by cases prior <;> rfl

theorem prefer_nonobject (v : Objects.Value) (nonObject : ∀ n, v ≠ .object n) :
    prefer (.normal ()) (.normal v) = .typeError := by
  cases v with
  | object n => exact False.elim (nonObject n rfl)
  | _ => rfl

theorem pending (prior : Exit) (v : Objects.Value) :
    (Step.awaitResult prior v).resume none = none := rfl

theorem after_get {call : Calls S} {callable id prior fuel} {h t : Heap S}
    {value : ResultValue}
    (read : Objects.get call h id returnKey (.object id) fuel = some (value,t)) :
    close call callable h id prior fuel = some (useMethod call callable id prior t value) := by
  unfold close
  rw [read]
  rfl

theorem getter_throws {call : Calls S} {id fuel} {h t : Heap S} {e : Objects.Value}
    (callable : ObjectId → Bool) (prior : Exit)
    (read : Objects.get call h id returnKey (.object id) fuel = some (.throwValue e,t)) :
    close call callable h id prior fuel = some (.done (prefer prior (.throwValue e)),t) :=
  after_get read

theorem absent {call : Calls S} {id fuel} {h t : Heap S}
    (callable : ObjectId → Bool) (prior : Exit)
    (read : Objects.get call h id returnKey (.object id) fuel = some (.normal .undef,t)) :
    close call callable h id prior fuel = some (.done prior,t) := after_get read

theorem non_callable {call : Calls S} {callable : ObjectId → Bool} {id fuel f}
    {h t : Heap S} (prior : Exit)
    (read : Objects.get call h id returnKey (.object id) fuel = some (.normal (.object f),t))
    (disabled : callable f = false) :
    close call callable h id prior fuel = some (.done (prefer prior .typeError),t) := by
  rw [after_get read,useMethod,disabled]
  rfl

theorem method_called {call : Calls S} {callable : ObjectId → Bool} {id fuel f}
    {h t u : Heap S} {output : ResultValue} (prior : Exit)
    (read : Objects.get call h id returnKey (.object id) fuel = some (.normal (.object f),t))
    (enabled : callable f = true) (run : call f (.object id) [] t = (output,u)) :
    close call callable h id prior fuel = some (afterCall prior output,u) := by
  rw [after_get read,useMethod,enabled,run]
  rfl

-- If a body already threw and a close completed, the same exception wins.
-- For the awaiting branch the premise explicitly requires a settled result.
private theorem use_throw {call : Calls S} {callable : ObjectId → Bool}
    {id e} {h t : Heap S} {value : ResultValue} {step : Step}
    (run : useMethod call callable id (.throwValue e) h value = (step,t)) :
    ∀ result, step.resume (some result) = some (.throwValue e) := by
  intro result
  cases value with
  | typeError | throwValue _ => cases run; rfl
  | normal v =>
    cases v with
    | primitive d => cases d <;> cases run <;> rfl
    | symbol _ => cases run; rfl
    | object f =>
      rw [useMethod] at run
      cases test : callable f with
      | false => rw [test] at run; cases run; rfl
      | true =>
        cases invoke : call f (.object id) [] h with
        | mk out w =>
          rw [test,invoke] at run
          cases out <;> cases run <;> rfl

theorem close_throw {call : Calls S} {callable : ObjectId → Bool}
    {id e fuel} {h t : Heap S} {step : Step}
    (run : close call callable h id (.throwValue e) fuel = some (step,t))
    (result : ResultValue) : step.resume (some result) = some (.throwValue e) := by
  cases read : Objects.get call h id returnKey (.object id) fuel with
  | none => unfold close at run; rw [read] at run; cases run
  | some pair =>
    obtain ⟨value,u⟩ := pair
    rw [after_get read] at run
    exact use_throw (Option.some.inj run) result

-- Changing the prior completion cannot suppress a getter or method call.
-- This proves equality of the entire final heap.
theorem use_effects (call : Calls S) (callable : ObjectId → Bool) (id : ObjectId)
    (a b : Exit) (h : Heap S) (v : ResultValue) :
    (useMethod call callable id a h v).2 = (useMethod call callable id b h v).2 := by
  cases v with
  | typeError | throwValue _ => rfl
  | normal value =>
    cases value with
    | primitive d => cases d <;> rfl
    | symbol _ => rfl
    | object f =>
      rw [useMethod,useMethod]
      cases callable f <;> rfl

theorem close_effects (call : Calls S) (callable : ObjectId → Bool)
    (h : Heap S) (id : ObjectId) (a b : Exit) (fuel : Nat) :
    (close call callable h id a fuel).map Prod.snd =
      (close call callable h id b fuel).map Prod.snd := by
  cases read : Objects.get call h id returnKey (.object id) fuel with
  | none => unfold close; rw [read]; rfl
  | some pair =>
    obtain ⟨value,t⟩ := pair
    rw [after_get read,after_get read]
    exact congrArg some (use_effects call callable id a b t value)

end JsProof.Test262.AsyncClose
