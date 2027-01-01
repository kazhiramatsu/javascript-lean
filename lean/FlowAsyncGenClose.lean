import FlowAsyncGenPromise

/-! Closing a direct adapter waits for its return promise. A suspended
    yield-star first awaits the return value and then adapter closure.
    Carry the original fault until the outer close job sees completion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def closeArray (reason : Option Fault) : Action :=
  .read fun w =>
    let t := {(w.push (.close reason)) with phase := Phase.closing}
    let id := t.tasks.fresh
    let obj := t.nextObject
    .write t <| result Async.undef true <| allocate <|
      follow (settle id (.fulfilled (.object obj))) (subscribe id (.closed obj reason))

theorem array_exact (reason : Option Fault) :
    Exact (closeArray reason) s (s.closeArray reason) := by
  apply Exact.read
  apply Exact.write
  apply result_exact
  apply allocate_exact
  exact Exact.follow (settle_exact _ _) fun _ => subscribe_exact _ _

def closeDelegate (reason : Option Fault) : Action :=
  .read fun w =>
    let t := {(w.push (.close reason)) with phase := Phase.closing,stream := Stream.returning}
    let dest := t.tasks.fresh
    .write t <| allocate <| allocate <|
      follow (settle (dest+1) Async.unitResult) <|
        follow (subscribe (dest+1) (.returnValue dest)) (subscribe dest (.delegateClosed reason))

theorem delegate_exact (reason : Option Fault) :
    Exact (closeDelegate reason) s (s.closeDelegate reason) := by
  apply Exact.read
  apply Exact.write
  apply allocate_exact
  apply allocate_exact
  unfold World.closeDelegate
  apply Exact.follow (settle_exact _ _)
  intro u
  exact Exact.follow (subscribe_exact _ _) fun _ => subscribe_exact _ _

def close (reason : Option Fault) : Action :=
  .read fun w =>
    match w.stream with
    | .direct => closeArray reason
    | .suspendedYield => closeDelegate reason
    | _ => .blocked "cannot close the current stream"

theorem close_exact (reason : Option Fault) : Exact (close reason) s (s.close reason) := by
  rw [close,World.close]
  apply Exact.read
  cases s.stream
  · exact array_exact _
  · exact Exact.blocked
  · exact Exact.blocked
  · exact delegate_exact _
  all_goals exact Exact.blocked

def returnValue (dest : Nat) : Action :=
  .read fun w => require (w.stream = .returning) <|
    let t := {(w.push .returnValue) with stream := Stream.awaitingClose}
    let id := t.tasks.fresh
    let obj := t.nextObject
    .write t <| result Async.undef true <| allocate <|
      follow (settle id (.fulfilled (.object obj))) (subscribe id (.adapterClosed obj dest))

theorem return_exact (dest : Nat) : Exact (returnValue dest) s (s.returnValue dest) := by
  apply Exact.read
  unfold World.returnValue
  apply Exact.require
  apply Exact.write
  apply result_exact
  apply allocate_exact
  exact Exact.follow (settle_exact _ _) fun _ => subscribe_exact _ _

def adapterClosed (dest : Nat) : Action :=
  .read fun w => require (w.stream = .awaitingClose) <|
    .write {(w.push .adapterClosed) with stream := Stream.completed} <|
      result Async.undef true (settle dest (.fulfilled (.object w.nextObject)))

theorem closed_exact (dest : Nat) :
    Exact (adapterClosed dest) s (s.adapterClosed dest) := by
  apply Exact.read
  unfold World.adapterClosed
  apply Exact.require
  apply Exact.write
  exact result_exact (settle_exact _ _)

end JsProof.Test262.AsyncGenComposition
