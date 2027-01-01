import FlowAsyncPromiseDispatchCache

/-!
The reserve count is determined by the observer. Synchronous exceptions
reject the result before subscribing. A successful empty race remains
pending with its observer attached.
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

def chained : Route → Bool
  | .inlineReport => false
  | .aggregate | .fulfilled => true

def opening (f : File) : Step Call :=
  (AsyncLedger.allocate (chained f.route)).bind fun _ =>
    (Flow.Events.compile createSlot f.setup.values).bind (call f.operation f.setup f.target)

theorem reserve_eq (route : Route) :
    store (AsyncLedger.allocate (chained route)) {} = some route.reserve := by
  cases route <;> rfl

theorem opening_eq (f : File) :
    effect (opening f) {} = f.begin.map outcome := by
  rw [opening,Flow.Linear.resume,reserve_eq,File.begin]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.sequence,sources.effects]
  cases materialize f.route.reserve f.setup.values with
  | none => rfl
  | some p => obtain ⟨s,args⟩ := p; exact call_eq f.operation f.setup f.target args s

theorem opening_iff {f : File} {ctx : Context} {last : Cursor} :
    Flow.Runs machine (opening f) {} ⟨ctx,.ok last⟩ last.ledger ↔
      f.Registers ctx last := by
  rw [Flow.Linear.runs_iff,opening_eq,← File.begin_iff]
  cases f.begin with
  | none => constructor <;> intro h <;> cases h
  | some c => constructor <;> intro h <;> cases h <;> rfl

def settleCall (x : Call) : Step Unit :=
  match x.result with
  | .error _ => AsyncLedger.settle 0 AsyncPromiseIter.assertionFailure
  | .ok c =>
    if c.index == 0 then
      match x.context.operation with
      | .any => AsyncLedger.settle 0 aggregate
      | .all | .allSettled => AsyncLedger.settle 0 AsyncPromiseIter.arrayResult
      | .race => .done ()
    else .done ()

theorem settle_eq (x : Call) :
    store (settleCall x) x.cursor.ledger = x.settle := by
  rw [settleCall,Call.cursor,Call.settle]
  cases x.result with
  | error c => exact AsyncLedger.settle_eq _ _ c.ledger
  | ok c =>
    dsimp only
    cases c.index == 0 with
    | false => rfl
    | true =>
      cases x.context.operation with
      | race => rfl
      | _ => exact AsyncLedger.settle_eq 0 _ c.ledger

theorem connect_eq (route : Route) (w : Ledger) :
    store (AsyncLedger.connect (chained route)) w = route.subscribe w := by
  rw [AsyncLedger.connect_eq]
  cases route <;> rfl

def connect (x : Call) (route : Route) : Step Unit :=
  (settleCall x).bind fun _ => AsyncLedger.connect (chained route)

def initial (w : Ledger) : Loop := {batch := {ledger := w}}

theorem connect_eq_start (x : Call) (route : Route) :
    (store (connect x route) x.cursor.ledger).map initial = x.start route := by
  rw [connect,Flow.Linear.store_then,settle_eq,Call.start]
  cases x.settle with
  | none => rfl
  | some w =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [connect_eq]
    cases route.subscribe w <;> rfl

end JsProof.Test262.AsyncPromiseDispatchComposition
