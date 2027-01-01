import FlowAsyncPromiseDispatchStart
import FlowAsyncLedgerBatch
import Test262AsyncPromiseDispatchQueue

/-!
Resolve the aggregate according to the combinator and position, then
settle the discarded child. Only completed element jobs extend the
payload log. The observer sees precisely that completed prefix.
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

open AsyncPromiseIter (arrayResult undef Verdict)
open AsyncLedger (settleAt settleAt_eq)

def replace (b : Loop) (s : Ledger) := {b with batch := {b.batch with ledger := s}}

def focus : Flow.Linear.Projection Ledger Loop :=
  Flow.Linear.projection (fun b => b.batch.ledger) replace
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

abbrev Body := Code Loop

def settleLast (i n : Nat) (r : Outcome) : Body Unit :=
  if i+1 == n then settleAt focus 0 r else .done ()

def notify (op : AsyncPromiseIter.Op) (i n : Nat) (r : Outcome) : Body Unit :=
  match op,r with
  | .race,_ | .any,.fulfilled _ | .all,.rejected _ => settleAt focus 0 r
  | .any,.rejected _ => settleLast i n aggregate
  | .all,.fulfilled _ | .allSettled,_ => settleLast i n arrayResult

theorem settled (i : Nat) (r : Outcome) (b : Loop) :
    store (settleAt focus i r) b = (b.batch.ledger.settle i r).map (replace b) :=
  settleAt_eq ..

theorem notify_eq (op : AsyncPromiseIter.Op) (i n : Nat) (r : Outcome) (b : Loop) :
    store (notify op i n r) b = (element op b.batch.ledger i n r).map (replace b) := by
  cases op <;> cases r <;> rw [notify,element] <;> first
    | exact settled ..
    | rw [settleLast]; cases i+1 == n
      · rfl
      · exact settled ..

def deliver (op : AsyncPromiseIter.Op) (i n child : Nat) (r : Outcome) : Body Unit :=
  .read fun b => insist (b.seen.length == i && i < n) <|
    (notify op i n r).bind fun _ =>
      (settleAt focus child undef).bind fun _ =>
        .read fun t => .write {t with seen := b.seen ++ [r]} (.done ())

theorem deliver_eq (op : AsyncPromiseIter.Op) (i n child : Nat) (r : Outcome) (b : Loop) :
    store (deliver op i n child r) b = b.put op i n child r := by
  rw [deliver,Flow.Linear.store_read,Loop.put]
  cases b.seen.length == i && decide (i < n) with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,Flow.Linear.store_then,notify_eq]
    change (_ >>= _) = (element op b.batch.ledger i n r >>= _)
    cases element op b.batch.ledger i n r with
    | none => rfl
    | some w =>
      dsimp only [Option.bind_eq_bind,Option.map,Option.bind]
      rw [Flow.Linear.store_then,settled]
      change ((w.settle child undef).map _ >>= _) = _
      cases w.settle child undef <;> rfl

theorem holds_eq (setup : Setup) (c : Counts) (errors : Option Nat) (xs : List Check) :
    xs.all (Check.holds setup c errors) = holdsAll setup c errors xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.all_cons,holdsAll,ih]

def decision (f : File) (c : Counts) (r : Outcome) : Body Verdict :=
  .read fun b =>
    match f.route.observer b.seen r with
    | none => .done .complaint
    | some errors => (AsyncLedger.test (Check.holds f.setup c errors) f.checks).bind fun good =>
      .done (if good then .verified else .assertion)

theorem decision_eq (f : File) (c : Counts) (r : Outcome) (b : Loop) :
    effect (decision f c r) b = some (f.decision c b.seen r,b) := by
  rw [decision,effect,File.decision]
  cases f.route.observer b.seen r with
  | none => rfl
  | some errors =>
    dsimp only
    rw [Flow.Linear.sequence,AsyncLedger.test_eq,holds_eq]
    rfl

end JsProof.Test262.AsyncPromiseDispatchComposition
