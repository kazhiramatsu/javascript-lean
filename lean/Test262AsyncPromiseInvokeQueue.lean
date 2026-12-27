import Test262AsyncPromiseInvokeExec

/-!
The returned promise is already rejected when the listener is installed.
The ordinary chain has an additional report reaction. A single rejection
listener with inline $DONE does not run that second job. Its assertion
failure leaves a rejected unobserved child.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInvoke
open AsyncPromiseIter (Batch Ledger Trace countEvent bindSome undef assertionFailure
  reserved listen queued observed posted delivered Verdict)

def Reason.value : Reason → Async.Value
  | .typeError => .object 0
  | .saved => .testError 0
  | .record => .object 3
  | .unreachable => .testError 1
  | .cleanup => .testError 3

theorem Reason.injective {x y : Reason} (same : x.value = y.value) : x = y := by
  cases x <;> cases y <;> cases same <;> rfl

def Assertion.holds (log : Trace) (payload : Async.Value) : Assertion → Bool
  | .typeError => payload == Reason.typeError.value
  | .sameValue reason => payload.same reason.value
  | .strict reason => payload == reason.value
  | .advances n => countEvent .increment log == n
  | .closes n => countEvent .returned log == n

theorem same_saved (log : Trace) (actual expected : Reason) :
    Assertion.holds log actual.value (.sameValue expected) = true ↔ actual = expected := by
  rw [Assertion.holds,Async.Value.same_iff]
  exact ⟨Reason.injective,congrArg Reason.value⟩

theorem strict_saved (log : Trace) (actual expected : Reason) :
    Assertion.holds log actual.value (.strict expected) = true ↔ actual = expected := by
  rw [Assertion.holds,beq_iff_eq]
  exact ⟨Reason.injective,congrArg Reason.value⟩

def accepts (log : Trace) (payload : Async.Value) : List Assertion → Bool
  | [] => true
  | a::rest => a.holds log payload && accepts log payload rest

theorem accepts_iff (log : Trace) (payload : Async.Value) (checks : List Assertion) :
    accepts log payload checks = true ↔ ∀ a ∈ checks, a.holds log payload = true := by
  induction checks with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons a rest ih =>
    rw [accepts,Bool.and_eq_true]
    constructor
    · rintro ⟨yes,more⟩ item hit
      cases hit with
      | head => exact yes
      | tail _ hit => exact ih.mp more _ hit
    · intro all
      exact ⟨all _ (.head _),ih.mpr (fun x h => all x (.tail _ h))⟩

def Route.initial : Route → Ledger
  | .chain => reserved
  | .inlineReport => ({} : Ledger).alloc.alloc

def Route.rejected (mode : Route) (value : Async.Value) : Option Ledger :=
  mode.initial.settle 0 (.rejected value)

def Route.subscribe (mode : Route) (s : Ledger) : Option Ledger :=
  match mode with
  | .chain => listen s
  | .inlineReport => s.subscribe 0 .inspect

def Route.start (mode : Route) (payload : Async.Value) : Option Batch := do
  let s ← mode.rejected payload
  return {ledger := ← mode.subscribe s}

def Route.waiting (mode : Route) (r : Async.Outcome) : Batch :=
  match mode with
  | .chain => queued r
  | .inlineReport =>
    {ledger := {mode.initial.put 0 (.settled r) with queue := [(.inspect,r)]}}

theorem rejected_before_then (mode : Route) (why : Reason) :
    ∃ s, mode.rejected why.value = some s ∧ s.lookup 0 = some (.settled (.rejected why.value)) ∧
      s.queue = [] ∧ s.unhandled = [0] ∧
      mode.subscribe s = some (mode.waiting (.rejected why.value)).ledger := by
  refine ⟨{mode.initial.put 0 (.settled (.rejected why.value)) with unhandled := [0]},?_⟩
  cases mode <;> cases why <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem starts (mode : Route) (why : Reason) :
    mode.start why.value = some (mode.waiting (.rejected why.value)) := by
  cases mode <;> cases why <;> rfl

def publish (mode : Route) (b : Batch) (payload : Async.Value) (ok : Bool) :
    Option Batch := do
  let verdict : Verdict := if ok then .verified else .assertion
  let issued := if mode == .inlineReport && ok then [true] else []
  let s ← b.ledger.settle 1 verdict.result
  return {b with
    ledger := s, verdict := some verdict, inspected := some (.rejected payload)
    notices := b.notices ++ issued}

def inspect (f : File) (log : Trace) (b : Batch) : Option Batch := do
  let (.inspect,.rejected payload)::tail := b.ledger.queue | none
  publish f.route (b.shift tail) payload (accepts log payload (f.first :: f.checks))

theorem inspect_waiting (f : File) (log : Trace) (value : Async.Value) :
    inspect f log (f.route.waiting (.rejected value)) =
      publish f.route ((f.route.waiting (.rejected value)).shift []) value
        (accepts log value (f.first :: f.checks)) := by
  obtain ⟨_,_,_,_,_,_,route⟩ := f
  cases route <;> rfl

def Route.finish (mode : Route) (b : Batch) : Option Batch := do
  match mode with
  | .inlineReport => return b
  | .chain =>
    let (.report,r)::tail := b.ledger.queue | none
    (b.shift tail).finish r

def File.runRejection (f : File) (failed : Failure) : Option Batch := do
  let b ← f.route.start failed.reason.value
  let next ← inspect f failed.log b
  f.route.finish next

def File.run (f : File) : Option Batch := do
  f.runRejection (← firstFailure f.operation f.invocation f.input)

def File.check (f : File) : Bool := f.run.any Batch.complete

def Route.last (mode : Route) (r : Async.Outcome) (ok : Bool) : Batch :=
  let verdict : Verdict := if ok then .verified else .assertion
  match mode with
  | .chain => delivered r verdict
  | .inlineReport =>
    let s := (mode.initial.put 0 (.settled r)).notify 1 [] verdict.result
    { ledger := s, inspected := some r, verdict := some verdict
      notices := if ok then [true] else [] }

theorem Route.verified (mode : Route) (r : Async.Outcome) (ok : Bool) :
    (mode.last r ok).complete = ok := by
  cases mode <;> cases ok <;> rfl

theorem Route.final_payload (mode : Route) (r : Async.Outcome) (ok : Bool) :
    (mode.last r ok).inspected = some r ∧ (mode.last r ok).ledger.lookup 0 = some (.settled r) := by
  cases mode <;> cases ok <;> exact ⟨rfl,rfl⟩

theorem inline_assertion (r : Async.Outcome) :
    let b := Route.inlineReport.last r false
    b.notices = [] ∧ b.ledger.unhandled = [1] ∧
    b.ledger.lookup 1 = some (.settled assertionFailure) := ⟨rfl,rfl,rfl⟩

theorem chained_assertion (r : Async.Outcome) :
    let b := Route.chain.last r false
    b.notices = [false] ∧ b.ledger.unhandled = [] ∧
    b.ledger.lookup 1 = some (.settled assertionFailure) := ⟨rfl,rfl,rfl⟩

theorem File.runRejection_eq (f : File) (failed : Failure) :
    f.runRejection failed = some (f.route.last (.rejected failed.reason.value)
      (accepts failed.log failed.reason.value (f.first :: f.checks))) := by
  unfold runRejection
  rw [starts]
  change (inspect f failed.log (f.route.waiting (.rejected failed.reason.value)) >>=
    f.route.finish) = _
  rw [inspect_waiting]
  cases accepts failed.log failed.reason.value (f.first :: f.checks) <;> cases f.route <;> rfl

end JsProof.Test262.AsyncPromiseInvoke
