import FlowAsyncLedger
import Test262AsyncPromiseIterQueue

/-!
A client can focus one settlement on its embedded ledger without losing
any unrelated fields. Check the remaining queue, rejection tracking,
settled slots and the observer and host reports independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncLedger
open AsyncPromiseIter (Ledger Batch Work Phase)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

variable {S A : Type}

def settleAt (l : Flow.Linear.Projection Ledger S) (i : Nat) (r : Outcome) : Code S Unit :=
  AsyncTaskComposition.operation l (.settle i r)

theorem settleAt_eq (l : Flow.Linear.Projection Ledger S) (i : Nat) (r : Outcome) (s : S) :
    store (settleAt l i r) s = ((l.view s).settle i r).map (l.put s) :=
  AsyncTaskComposition.operation_eq ..

def batch : Flow.Linear.Projection Ledger Batch :=
  Flow.Linear.projection Batch.ledger (fun b w => {b with ledger := w})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def test (p : A → Bool) : List A → Code S Bool
  | [] => .done true
  | x::xs => .read fun _ => if p x then test p xs else .done false

theorem test_eq (p : A → Bool) (xs : List A) (s : S) :
    effect (test p xs) s = some (xs.all p,s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [test,effect,List.all_cons]
    cases p x with
    | false => rfl
    | true => exact ih

def checks (b : S → Batch) : List (S → Bool) :=
  [fun s => (b s).ledger.queue.isEmpty,
   fun s => (b s).ledger.unhandled.isEmpty,
   fun s => (List.range (b s).ledger.fresh).all (fun i =>
     match (b s).ledger.lookup i with
     | some (.settled _) => true
     | _ => false),
   fun s => (b s).inspected.isSome,
   fun s => (b s).verdict == some .verified,
   fun s => (b s).notices == [true]]

theorem checks_eq (b : S → Batch) (s : S) : (checks b).all (· s) = (b s).complete := by
  simp only [checks,Batch.complete,Batch.quiet,List.all_cons,List.all_nil,Bool.and_true,
    Bool.and_assoc]
  rfl

end JsProof.Test262.AsyncLedger
