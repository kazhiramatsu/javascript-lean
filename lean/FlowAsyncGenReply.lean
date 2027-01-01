import FlowAsyncGenPromise
import Test262AsyncGenOrder

/-! Drain generator requests in order. The first reply carries the
    possible exception. Later next requests always resolve done. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncGenComposition
open AsyncGen
open Flow (Runs)

variable {p : AsyncGen.Program} {s t u : World} {sys : System}
  {j : Job} {jobs : List Job}

def reply (form : Form) (id : Nat) (reason : Option Fault) : Action :=
  .read fun w =>
    .write (w.push (.reply id reason)) <|
      match reason with
      | some e => reject id e
      | none =>
        match form with
        | .function => settle id Async.unitResult
        | .generator =>
          result Async.undef true (settle id (.fulfilled (.object w.nextObject)))

theorem reply_exact (form : Form) (id : Nat) (reason : Option Fault) :
    Exact (reply form id reason) s (s.reply form id reason) := by
  apply Exact.read
  apply Exact.write
  cases reason with
  | some => exact reject_exact _ _
  | none =>
    cases form with
    | function => exact settle_exact _ _
    | generator => exact result_exact (settle_exact _ _)

def remaining : List Nat → Action
  | [] => .read fun w => .write {w with phase := .completed, requests := []} (.done ())
  | id :: rest => .read fun w => .write {w with requests := rest}
      (follow (reply .generator id none) (remaining rest))

theorem remaining_exact (ids : List Nat) :
    Exact (remaining ids) s (s.drainRequests ids) := by
  induction ids generalizing s with
  | nil => exact Exact.read Exact.stop
  | cons id rest ih =>
    rw [remaining,World.drainRequests]
    apply Exact.read
    apply Exact.write
    exact Exact.follow (reply_exact _ _ _) fun _ => ih

def finish (form : Form) (reason : Option Fault) : Action :=
  .read fun w =>
    match w.requests with
    | [] => .blocked "missing async request"
    | id :: rest =>
      require (form == .generator || rest.isEmpty) <|
        .write {w with phase := .draining,requests := rest}
          (follow (reply form id reason) (remaining rest))

theorem finish_exact (form : Form) (reason : Option Fault) :
    Exact (finish form reason) s (s.finish form reason) := by
  rw [finish,World.finish]
  apply Exact.read
  cases s.requests with
  | nil => exact Exact.blocked
  | cons id rest =>
    apply Exact.require
    apply Exact.write
    exact Exact.follow (reply_exact _ _ _) fun _ => remaining_exact _

theorem finish_fifo {id : Nat} {rest : List Nat} {reason : Option Fault}
    (ids : s.requests = id :: rest) (run : Runs sys (finish .generator reason) s () t) :
    t.phase = .completed ∧ t.requests = [] ∧
      t.trace = s.trace ++ [.reply id reason] ++ rest.map (fun i => Event.reply i none) :=
  World.finish_fifo ids ((finish_exact _ _).mp run)

end JsProof.Test262.AsyncGenComposition
