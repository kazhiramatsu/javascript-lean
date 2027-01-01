import FlowAsyncPromiseIterState

/-! A native iterator offers one code point per loop iteration. Its
    resolution and then subscription happen before the next advance.
    Allocating both local names up front follows the ledger convention. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseIterComposition
open Values
open AsyncPromiseIter (Subject Event File Failure Attempt Work Ledger Batch Phase)
open Flow (Runs)

open AsyncPromiseIter (nativeEvents arrayResult)
variable {A : Type} {m : System} {s : World} {v : A}

def send (i total : Nat) (x : Text) (k : Code A) : Code A :=
  emit [.advance,.doneGet,.valueGet,.resolveCall] <|
    .read fun w =>
      let input := w.ledger.fresh
      let derived := w.ledger.alloc.fresh
      allocate <| allocate <|
        record (fun p => p.settle input (.fulfilled (.scalar (.text x)))) <|
          emit [.thenGet,.thenCall] <|
            record (fun p => p.subscribe input (.element i total derived)) k

def iterateNative (i total : Nat) (xs : List Text) (v : A) : Code A :=
  match xs with
  | [] => emit [.advance,.doneGet] (.done v)
  | x::more => send i total x (iterateNative (i+1) total more v)

theorem iterate_exact (i total : Nat) (xs : List Text) :
    Stage m (iterateNative i total xs v) s v
      (AsyncPromiseIter.sendAll s.ledger i total xs) (nativeEvents xs) := by
  induction xs generalizing i s with
  | nil => exact Stage.emitted [.advance,.doneGet] Stage.done
  | cons x more ih =>
    rw [iterateNative,send,AsyncPromiseIter.sendAll,AsyncPromiseIter.send,nested]
    apply Stage.emitted [.advance,.doneGet,.valueGet,.resolveCall]
    apply Stage.read
    apply Stage.allocate
    apply Stage.allocate
    apply Stage.record
    intro settled
    apply Stage.emitted [.thenGet,.thenCall]
    apply Stage.record
    intro ready
    exact ih _

def native (op : AsyncPromiseIter.Op) (xs : List Text) : Code Items :=
  match xs with
  | [] =>
    emit [.advance,.doneGet] <|
      match op with
      | .race => .done (.ok [])
      | .any => record (fun p => p.settle 0 (.rejected Failure.emptyAggregate.value)) (.done (.ok []))
      | .all | .allSettled => record (fun p => p.settle 0 arrayResult) (.done (.ok []))
  | x :: more => iterateNative 0 (more.length+1) (x :: more) (.ok xs)

theorem native_exact (ready : s.ledger = AsyncPromiseIter.reserved)
    (op : AsyncPromiseIter.Op) (xs : List Text) :
    Stage m (native op xs) s (.ok xs) (AsyncPromiseIter.prepareAggregate op (.ok xs))
      (nativeEvents xs) := by
  cases xs with
  | nil =>
    cases op <;>
      rw [native,AsyncPromiseIter.prepareAggregate,← ready] <;>
      apply Stage.emitted [.advance,.doneGet] <;>
      first | exact Stage.done | exact Stage.change _
  | cons x more =>
    rw [native,AsyncPromiseIter.prepareAggregate,← ready]
    exact iterate_exact _ _ _

def reject (why : Failure) : Code Items :=
  record (fun p => p.settle 0 (.rejected why.value)) (.done (.error why))

theorem reject_exact (ready : s.ledger = AsyncPromiseIter.reserved)
    (op : AsyncPromiseIter.Op) (why : Failure) :
    Stage m (reject why) s (.error why) (AsyncPromiseIter.prepareAggregate op (.error why)) [] := by
  rw [AsyncPromiseIter.prepareAggregate,← ready]
  exact Stage.change _

end JsProof.Test262.AsyncPromiseIterComposition
