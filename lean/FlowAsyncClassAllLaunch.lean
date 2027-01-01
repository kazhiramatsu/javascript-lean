import FlowAsyncClassAllPorts

/-! Calls and awaits are interleaved in argument evaluation order.
    No resolve-element subscriber is installed by this pass. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

variable {b : Batch} {next : BCode Unit}

def awaited (x : Async.Value) (job : Work) (k : BCode Unit) : BCode Unit :=
  .read fun b =>
    let id := b.ledger.fresh
    allocate <| record (fun p => p.settle id (.fulfilled x)) <|
      record (fun p => p.subscribe id job) k

theorem Goes.awaited (x : Async.Value) (job : Work) {f : Ledger → Option Batch}
    (ok : ∀ p, Updates next (b.store p) (f p)) :
    Updates (awaited x job next) b (AsyncClassAll.awaited b.ledger x job >>= f) := by
  apply Goes.read
  apply Goes.allocate
  rw [AsyncClassAll.awaited,nested]
  apply Goes.record
  intro p
  apply Goes.record
  exact fun l => ok l

def launch (a : Argument) (k : Nat → BCode Unit) : BCode Unit :=
  .read fun b =>
    let id := b.ledger.fresh
    match a with
    | .simple x =>
      let result := b.ledger.alloc.fresh
      allocate <| allocate <| awaited (.scalar x) (.privateReturn id) <|
        record (fun p => p.subscribe id (.publicReturn result)) (k result)
    | .delegated p =>
      allocate <| awaited (.object p.input) (.argument p id) (k id)

theorem Goes.launch (a : Argument) {k : Nat → BCode Unit} {f : Nat × Ledger → Option Batch}
    (ok : ∀ id p, Updates (k id) (b.store p) (f (id,p))) :
    Updates (launch a k) b (AsyncClassAll.launchOne b.ledger a >>= f) := by
  apply Goes.read
  cases a with
  | simple x =>
    apply Goes.allocate
    rw [AsyncClassAll.launchOne,nested]
    apply Goes.allocate
    apply Goes.awaited
    intro p
    rw [nested]
    apply Goes.record
    exact fun l => ok _ l
  | delegated p =>
    apply Goes.allocate
    rw [AsyncClassAll.launchOne,nested]
    apply Goes.awaited
    exact fun l => ok _ l

open AsyncClassAll (Call)

def arguments (kind : Flavor) (table : Table) (calls : List Call)
    (k : List Nat → BCode Unit) : BCode Unit :=
  match calls with
  | [] => k []
  | call :: more =>
    (classes.lift id (issue kind table call)).bind fun arg =>
      launch arg fun cap =>
        arguments kind table more fun ids => k (cap :: ids)

theorem Goes.arguments (kind : Flavor) (table : Table) (calls : List Call)
    {k : List Nat → BCode Unit} {f : List Nat × Store × Ledger → Option Batch}
    (ok : ∀ ids h p, Updates (k ids) {b with heap := h, ledger := p} (f (ids,h,p))) :
    Updates (arguments kind table calls k) b
      (AsyncClassAll.arguments kind table b.heap b.ledger calls >>= f) := by
  induction calls generalizing b k f with
  | nil => exact ok [] _ _
  | cons call more ih =>
    rw [AsyncClassAllComposition.arguments,AsyncClassAll.arguments,nested]
    apply Goes.classCall issue_exact
    intro a h
    rw [nested]
    apply Goes.launch
    intro cap p
    rw [nested]
    apply ih
    exact fun ids t q => ok (cap :: ids) t q

end JsProof.Test262.AsyncClassAllComposition
