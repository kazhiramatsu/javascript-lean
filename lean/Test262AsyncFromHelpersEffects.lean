import Test262AsyncFromSync

/-!
A closed method may expose arguments.length, increment a getter count,
increment a return count or run one finally block. Reads fold the events
already executed. Planned operations beyond the next pause cannot affect
a current observation. The counter updates are independent of job ids.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (Event Request Payload Wrapper Iterator Method Record)

def argumentsLength (r : Request) := if r.argument.isSome then 1 else 0

theorem omitted (op : AsyncFromSync.Op) :
    argumentsLength ⟨op,none⟩ = 0 ∧
    argumentsLength (Request.forward ⟨op,none⟩) = 1 ∧
    (Request.mk op none).value = (Request.forward ⟨op,none⟩).value := ⟨rfl,rfl,rfl⟩

inductive Watch where
  | quiet
  | arity (op : AsyncFromSync.Op)
  | getter (op : AsyncFromSync.Op)
  | cleanup
  | finalizer
  deriving Repr, DecidableEq, Lean.ToExpr

def Watch.initial : Watch → Option Nat
  | .quiet | .arity _ => none
  | _ => some 0

def Watch.update (watch : Watch) (value : Option Nat) (event : Event) : Option Nat :=
  match watch, event with
  | .arity op, .call r =>
    if r.op = op then some (argumentsLength r) else value
  | .getter op, .get other => if op = other then value.map Nat.succ else value
  | .cleanup, .call ⟨.leave,_⟩ | .finalizer, .call ⟨.leave,_⟩ => value.map Nat.succ
  | _, _ => value

def Watch.read (watch : Watch) (es : List Event) : Option Nat :=
  es.foldl watch.update watch.initial

def Watch.expected : Watch → Option Nat
  | .quiet => none
  | .arity _ => some 0
  | _ => some 1

theorem read_append (watch : Watch) (es rest : List Event) :
    watch.read (es ++ rest) = rest.foldl watch.update (watch.read es) := by
  have split (xs : List Event) (v : Option Nat) :
      (xs ++ rest).foldl watch.update v =
        rest.foldl watch.update (xs.foldl watch.update v) := by
    induction xs generalizing v with
    | nil => rfl
    | cons e xs ih => exact ih (watch.update v e)
  exact split es watch.initial

theorem callback_arity (es : List Event) (req : Request) :
    (Watch.arity req.op).read (es ++ [.call req]) = some (argumentsLength req) := by
  rw [read_append]
  cases req with
  | mk op arg => cases op <;> rfl

theorem getter_increments (es : List Event) (op : AsyncFromSync.Op) :
    (Watch.getter op).read (es ++ [.get op]) =
      ((Watch.getter op).read es).map Nat.succ := by
  rw [read_append]
  cases op <;> rfl

theorem close_called_once (es : List Event) (watch : Watch)
    (h : watch = .cleanup ∨ watch = .finalizer) :
    watch.read (es ++ [.close,.get .leave,.call ⟨.leave,none⟩]) =
      (watch.read es).map Nat.succ := by
  rw [read_append]
  rcases h with rfl|rfl <;> rfl

theorem no_call_after_get_failure (es : List Event) (e : Payload) :
    Watch.cleanup.read (es ++ (AsyncFromSync.close (.getThrows e) none).events) =
      Watch.cleanup.read es ∧
    (Watch.getter .leave).read (es ++ (AsyncFromSync.close (.getThrows e) none).events) =
      ((Watch.getter .leave).read es).map Nat.succ := by
  rw [read_append,read_append]
  exact ⟨rfl,rfl⟩

theorem missing_throw (es : List Event) (arg : Option Payload) (i : Iterator)
    (h : i.raise = .absent ∨ i.raise = .nullish) :
    let out := AsyncFromSync.adapter i ⟨.raise,arg⟩
    out.result = .reject ((AsyncFromSync.cleanup i.leave).2.getD (.fault .missingThrow)) ∧
    (Watch.getter .raise).read (es ++ out.events) =
      ((Watch.getter .raise).read es).map Nat.succ := by
  dsimp only
  rw [AsyncFromSync.throw_absent i arg h,read_append]
  cases i.leave <;> exact ⟨rfl,rfl⟩

theorem wrapper_wait_preserves (watch : Watch) (v : Option Nat)
    (r : AsyncFromSync.Result) :
    watch.update v (.pause (.wrapper r)) = v := by cases watch <;> rfl

end JsProof.Test262.AsyncFromHelpers
