import FlowAsyncPromiseDispatchFresh
import FlowAsyncLedgerBatch
import Test262AsyncPromiseDispatchWalk

/-!
Synchronous probes execute before each wrapped call. A failing
resolve probe keeps the incoming ledger. A failing then probe keeps
the newly resolved promise and skips subscription.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseDispatchComposition
open AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Work Batch)
open AsyncLedger (Step)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

def testAll {S : Type} (xs : List Bool) : Code S Bool := AsyncLedger.test id xs

theorem test_eq {S : Type} (xs : List Bool) (s : S) :
    effect (testAll xs) s = some (accepted xs,s) := by
  have all : xs.all id = accepted xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.all_cons,accepted,ih]; rfl
  rw [testAll,AsyncLedger.test_eq,all]

def visit (ctx : Context) (s : Cursor) (x : Argument) : Step (Except Cursor Ledger) :=
  (testAll (checksResolve ctx.selected [x])).bind fun first =>
    if first then (resolveOne (ctx.selected.delegate x)).bind fun id =>
      (testAll (checksThen ctx s.counts.thenCalls id)).bind fun second =>
        if second then (attach ctx s.index id).bind fun _ => .read fun t => .done (.ok t)
        else .read fun t => .done (.error {s with ledger := t})
    else .done (.error s)

def active (r : Except Cursor Ledger) :=
  (r,match r with | .ok t => t | .error c => c.ledger)

theorem visit_eq (ctx : Context) (s : Cursor) (x : Argument) :
    effect (visit ctx s x) s.ledger = (trial ctx s x).map active := by
  rw [visit,Flow.Linear.sequence,test_eq,trial]
  dsimp only [Option.bind_eq_bind,Option.bind]
  cases accepted (checksResolve ctx.selected [x]) with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,Flow.Linear.sequence,resolve_eq]
    cases resolve s.ledger (ctx.selected.delegate x) with
    | none => rfl
    | some p =>
      obtain ⟨t,id⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind,Option.map,Prod.swap,ite_true]
      rw [Flow.Linear.sequence,test_eq]
      dsimp only [Option.bind_eq_bind,Option.bind]
      cases accepted (checksThen ctx s.counts.thenCalls id) with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl,Flow.Linear.resume,attach_eq]
        cases subscribe ctx t s.index id <;> rfl

theorem visit_iff {ctx : Context} {s : Cursor} {x : Argument} {after : Ledger} :
    Flow.Runs machine (visit ctx s x) s.ledger (.ok after) after ↔ Sent ctx s x after := by
  rw [Flow.Linear.runs_iff,visit_eq,← trial_iff]
  cases trial ctx s x with
  | none => constructor <;> intro h <;> cases h
  | some r => cases r <;> constructor <;> intro h <;> cases h <;> rfl

def walkPlan (ctx : Context) (s : Cursor) : List Argument → Step (Except Cursor Cursor)
  | [] => .done (.ok s)
  | x::xs => (visit ctx s x).bind fun r =>
    match r with
    | .error stopped => .done (.error stopped)
    | .ok t => walkPlan ctx (s.next ctx t) xs

def returned (r : Except Cursor Cursor) :=
  (r,match r with | .ok t | .error t => t.ledger)

theorem walk_eq (ctx : Context) (s : Cursor) (xs : List Argument) :
    effect (walkPlan ctx s xs) s.ledger = (walk ctx s xs).map returned := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [walkPlan,Flow.Linear.sequence,visit_eq,walk]
    cases trial ctx s x with
    | none => rfl
    | some r =>
      cases r with
      | error => rfl
      | ok t => exact ih (s.next ctx t)

theorem registered {ctx : Context} {s t : Cursor} {xs : List Argument} :
    Flow.VM.Trace expansion (Flow.VM.start (walkPlan ctx s xs) s.ledger)
      (Flow.VM.start (.done (.ok t)) t.ledger) ↔ Registered ctx s xs t := by
  rw [Flow.Linear.trace_iff,walk_eq,← walk_iff]
  cases walk ctx s xs with
  | none => constructor <;> intro h <;> cases h
  | some r => cases r <;> constructor <;> intro h <;> cases h <;> rfl

end JsProof.Test262.AsyncPromiseDispatchComposition
