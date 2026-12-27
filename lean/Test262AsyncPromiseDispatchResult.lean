import Test262AsyncPromiseDispatchOrder

/-!
An independent specification on the source values records the first
winner, the aggregate array identity or the AggregateError. A successful
check compares this specification and every ordered payload to the actual
reaction run, including the listener that runs after settlement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
open AsyncPromiseIter (Phase Batch bindSome arrayResult undef)

def SourceValue.outcome : SourceValue → Async.Outcome
  | .numeral n => .fulfilled (numberValue n)
  | .resolved => undef
  | .rejected n => .rejected (numberValue n)

def Setup.outcomes (setup : Setup) := setup.values.map SourceValue.outcome

def firstOf (rejected : Bool) (fallback : Async.Outcome) : List Async.Outcome → Async.Outcome
  | [] => fallback
  | x::xs => if x.isRejection == rejected then x else firstOf rejected fallback xs

def expected (op : AsyncPromiseIter.Op) (rs : List Async.Outcome) : Option Async.Outcome :=
  match op with
  | .all => some (firstOf true arrayResult rs)
  | .allSettled => some arrayResult
  | .any => some (firstOf false aggregate rs)
  | .race => rs.head?

theorem all_rejected (xs : List Nat) :
    expected .any (Setup.getter xs).outcomes = some aggregate := by
  change some (firstOf false aggregate _) = some aggregate
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

theorem first_wins (sub : Bool) (n : Nat) (xs : List Nat) :
    let items := (Setup.numbered sub (n::xs)).outcomes
    expected .race items = some (.fulfilled (numberValue n)) ∧
    expected .any items = some (.fulfilled (numberValue n)) := ⟨rfl,rfl⟩

structure ResultView where
  call : Call
  last : Loop
  deriving Repr

def File.run (f : File) : Option ResultView := do
  let call ← f.begin
  let first ← call.start f.route
  let last ← drain f call.cursor.counts first (call.plan f.route)
  return ⟨call,last⟩

def File.Execution (f : File) (out : ResultView) : Prop :=
  f.begin = some out.call ∧ ∃ first, out.call.start f.route = some first ∧
    Runs f out.call.cursor.counts first (out.call.plan f.route) out.last

theorem File.run_iff (f : File) (out : ResultView) : f.run = some out ↔ f.Execution out := by
  unfold run Execution
  constructor
  · intro ok
    obtain ⟨call,ready,ok⟩ := bindSome ok
    obtain ⟨first,started,ok⟩ := bindSome ok
    obtain ⟨last,ran,done⟩ := bindSome ok
    cases done
    exact ⟨ready,first,started,(drain_iff _ _ _ _ _).mp ran⟩
  · rintro ⟨ready,first,started,ran⟩
    refine thenSome ready ?_
    refine thenSome started ?_
    exact thenSome ((drain_iff _ _ _ _ _).mpr ran) rfl

theorem File.Execution.unique {f : File} {a b} (x : f.Execution a) (y : f.Execution b) : a = b :=
  Option.some.inj (((f.run_iff a).mpr x).symm.trans ((f.run_iff b).mpr y))

/-- If the final listener has no assertions, at least one synchronous
resolve assertion must actually run. A zero-element loop cannot supply it. -/
def File.observed (f : File) (call : Call) : Bool :=
  !f.checks.isEmpty || match call.context.input with
    | [] => false
    | x::_ => call.cursor.index != 0 && !(checksResolve call.context.selected [x]).isEmpty

def File.agrees (f : File) (out : ResultView) : Bool :=
  !out.call.aborted && !out.call.pending && f.observed out.call &&
    out.last.seen == f.setup.outcomes &&
    out.last.batch.inspected == expected f.operation f.setup.outcomes &&
    out.last.batch.complete

def File.Valid (f : File) (out : ResultView) : Prop :=
  out.call.aborted = false ∧ out.call.pending = false ∧ f.observed out.call = true ∧
    out.last.seen = f.setup.outcomes ∧
    out.last.batch.inspected = expected f.operation f.setup.outcomes ∧
    out.last.batch.complete = true

theorem File.agrees_iff (f : File) (out : ResultView) : f.agrees out = true ↔ f.Valid out := by
  simp only [agrees,Valid,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,and_assoc]

def File.Success (f : File) (out : ResultView) : Prop := f.Execution out ∧ f.Valid out

def File.check (f : File) : Bool := f.run.any f.agrees

theorem File.check_iff (f : File) : f.check = true ↔ ∃ out, f.Success out := by
  unfold check
  constructor
  · intro ok
    cases ran : f.run with
    | none => rw [ran] at ok; cases ok
    | some out =>
      rw [ran] at ok
      exact ⟨out,(f.run_iff _).mp ran,(f.agrees_iff _).mp ok⟩
  · rintro ⟨out,ran,valid⟩
    rw [(f.run_iff _).mpr ran]
    exact (f.agrees_iff _).mpr valid

end JsProof.Test262.AsyncPromiseDispatch
