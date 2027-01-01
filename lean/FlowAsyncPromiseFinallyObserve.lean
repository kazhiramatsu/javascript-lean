import FlowAsyncPromiseFinallyLaunch

/-!
Observer callbacks get the result as their single argument. A missing
rejection handler forwards the reason. Unexpected success instead
allocates an error and rejects the next promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseFinallyComposition
open AsyncPromiseFinally
open PromiseMethod (World Job Pair)
open Async (Outcome)
open Flow.Linear (effect store expansion fetch insist)


def handler (cap : Pair) (r : Outcome) (arity : Nat) : Code Unit :=
  .read fun s => .write (s.replace (s.world.log (.handler cap.dest r))) <|
    .read fun t => .write (t.replace (t.world.log (.argumentCount arity))) (.done ())

theorem handler_eq (cap : Pair) (r : Outcome) (n : Nat) (s : State) :
    store (handler cap r n) s = some (s.handler cap r n) := rfl

def report (v : Async.Value) (cap : Pair) : Code Unit :=
  .read fun s => .write (s.replace (s.world.report v)) (attempt cap Async.unitResult)

theorem report_eq (v : Async.Value) (cap : Pair) (s : State) :
    store (report v cap) s = s.report v cap := by
  rw [report,Flow.Linear.store_read,Flow.Linear.store_write,attempt_eq]
  rfl

def compare (cap : Pair) (xs : List Bool) := (validate xs).bind (attempt cap)

theorem compare_eq (cap : Pair) (xs : List Bool) (s : State) :
    store (compare cap xs) s = s.assertions cap xs := by
  rw [compare,Flow.Linear.store_bind,validate_eq]
  exact attempt_eq ..

def check (f : File) (cap : Pair) (r : Outcome) : Code Unit :=
  match f with
  | .resolving .. => .blocked "no observer on resolving route"
  | .thunk false .. =>
    match r with
    | .fulfilled _ => report Async.undef cap
    | .rejected e => report e cap
  | .thunk true .. =>
    match r with
    | .fulfilled _ => .blocked "missing failure"
    | .rejected e => report (if e = original then Async.undef else e) cap
  | .count _ n => .read fun s => compare cap [s.count == n]
  | .reuse b _ total hits i => .read fun s => compare cap (observeCalls s b total hits i)

theorem check_eq (f : File) (cap : Pair) (r : Outcome) (s : State) :
    store (check f cap r) s = observed f s cap r := by
  cases f with
  | resolving => rfl
  | thunk b => cases b <;> cases r <;> first | rfl | exact report_eq _ _ _
  | count | reuse => exact compare_eq _ _ _

def notify (f : File) (cap : Pair) (r : Outcome) : Code Unit :=
  .read fun s =>
    .write {s with observed := s.observed ++ [r]} <|
      if f.helper || f.initial.isRejection == r.isRejection then
        (handler cap r 1).bind fun _ => check f cap r
      else if r.isRejection then
        .read fun t => .write (t.replace (t.world.log (.handler cap.dest r))) (attempt cap r)
      else (handler cap r 1).bind fun _ => .read fun u =>
        .write (u.replace {u.world with nextObject := u.world.nextObject + 1}) <|
          attempt cap (.rejected (.testError u.world.nextObject))

theorem notify_eq (f : File) (cap : Pair) (r : Outcome) (s : State) :
    store (notify f cap r) s = observer f s cap r := by
  rw [notify,Flow.Linear.store_read,Flow.Linear.store_write,observer]
  cases (f.helper || f.initial.isRejection == r.isRejection) with
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.store_then,handler_eq]
    exact check_eq _ _ _ _
  | false =>
    rw [ite_eq_right (by decide)]
    cases r.isRejection with
    | true =>
      rw [ite_eq_left rfl,Flow.Linear.store_read,Flow.Linear.store_write,attempt_eq]; rfl
    | false =>
      rw [ite_eq_right (by decide),Flow.Linear.store_then,handler_eq]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.store_read,Flow.Linear.store_write,attempt_eq]; rfl

end JsProof.Test262.AsyncPromiseFinallyComposition
