import FlowAsyncClassAllLaunch

/-! Distinct subscribers retain their original argument positions.
    Reserve capabilities for the aggregate, comparison and notification
    before evaluating the arguments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

variable {b : Batch} {next : BCode Unit}

def subscribe (i : Nat) (ids : List Nat) (k : BCode Unit) : BCode Unit :=
  match ids with
  | [] => k
  | result :: more =>
    .read fun b =>
      let sink := b.ledger.fresh
      allocate <| record (fun p => p.subscribe result (.resolveElement i sink)) <|
        subscribe (i+1) more k

theorem Goes.subscribe (i : Nat) (ids : List Nat) {f : Ledger → Option Batch}
    (ok : ∀ p, Updates next (b.store p) (f p)) :
    Updates (subscribe i ids next) b (AsyncClassAll.subscribe b.ledger i ids >>= f) := by
  induction ids generalizing i b with
  | nil => exact ok _
  | cons cap more ih =>
    rw [AsyncClassAllComposition.subscribe,AsyncClassAll.subscribe,nested]
    apply Goes.read
    apply Goes.allocate
    apply Goes.record
    intro pending
    apply ih
    exact fun p => ok p

open AsyncClassAll (Call)

def begin (kind : Flavor) (table : Table) (calls : List Call) : BCode Unit :=
  check (!calls.isEmpty) <|
    .read fun b => .write {heap := b.heap} <|
      allocate <| allocate <| allocate <|
        arguments kind table calls fun ids =>
          subscribe 0 ids <| record (fun p => p.subscribe 0 .compare) <|
            record (fun p => p.subscribe 1 .notify) <|
              .read fun ready =>
                .write {ready with slots := List.replicate ids.length none} (.done ())

theorem begin_exact (kind : Flavor) (table : Table) (calls : List Call) :
    Updates (begin kind table calls) b (AsyncClassAll.begin kind table calls b.heap) := by
  rw [begin,AsyncClassAll.begin]
  apply Goes.check
  apply Goes.read
  apply Goes.write
  iterate 3 apply Goes.allocate
  apply Goes.arguments
  intro ids h p
  apply Goes.subscribe
  intro registered
  apply Goes.record
  intro observed
  apply Goes.record
  intro ready
  exact Goes.read Goes.stop

theorem ordered (kind : Flavor) (table : Table) (calls : List Call) {after : Batch}
    (ok : Runs batchVM (begin kind table calls) b () after) :
    ∃ ids pending registered observed,
      AsyncClassAll.Submitted kind table b.heap AsyncClassAll.reserved calls ids after.heap pending ∧
      ids.length = calls.length ∧ AsyncClassAll.subscribe pending 0 ids = some registered ∧
      registered.subscribe 0 .compare = some observed ∧ observed.subscribe 1 .notify = some after.ledger ∧
      AsyncClassAll.vacant after.slots = calls.length ∧ after.checked = none ∧
      after.reported = none :=
  AsyncClassAll.begun ((begin_exact _ _ _).mp ok)

end JsProof.Test262.AsyncClassAllComposition
