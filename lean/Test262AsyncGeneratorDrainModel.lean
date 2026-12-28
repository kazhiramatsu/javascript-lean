import Test262AsyncGeneratorRequestsBuffer
import Test262PromiseSpecTheorems

/-!
ECMA-262 (2025) §§27.6.1, 27.6.3.4–5, 27.6.3.9–10.
Valid requests once the generator body cannot resume. Fresh native
capabilities and non-thenable iterator results are supplied by the
caller. This layer records calls to Resolve and Reject, not the order
in which user reactions attached to those promises eventually run.

Drain stops at the first return, keeping that request in the queue.
PromiseResolve may call user code and enqueue more requests before
it either throws or installs a reaction. A completed body and a
generator in the process of draining are therefore different states.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Record ended)

inductive Request where
  | next (id : Nat) (ignored : Async.Value)
  | raise (id : Nat) (error : Async.Value)
  | leave (id : Nat) (argument : Async.Value)
  deriving Repr

def Request.id : Request → Nat
  | .next i _ | .raise i _ | .leave i _ => i

inductive Drain : List Request → List Record → List Request → Prop
  | done : Drain [] [] []
  | pause {i v rest} : Drain (.leave i v :: rest) [] (.leave i v :: rest)
  | next {i x rest out tail} : Drain rest out tail →
      Drain (.next i x :: rest) ((i,ended) :: out) tail
  | raise {i e rest out tail} : Drain rest out tail →
      Drain (.raise i e :: rest) ((i,.reject e) :: out) tail

/-- A waiting head remains in place. Appending a reentrant request
costs one cons. Rotate the rear list only when the front empties. -/
inductive Queue where
  | idle
  | waiting (id : Nat) (value : Async.Value) (front rear : List Request)
  deriving Repr

def Queue.contents : Queue → List Request
  | .idle => []
  | .waiting i v front rear => .leave i v :: (front ++ rear.reverse)

/-- The recursive path only moves to the next request. No native call
stack is needed for a run of next or throw requests. -/
def flush (rear : List Request) (acc : List Record) : List Request → Queue × List Record
  | [] => (.idle,acc)
  | .leave i v :: front => (.waiting i v front rear,acc)
  | .next i _ :: front => flush rear ((i,ended) :: acc) front
  | .raise i e :: front => flush rear ((i,.reject e) :: acc) front

def drain (front rear : List Request) (acc : List Record := []) : Queue × List Record :=
  let (q,rs) := match flush rear acc front with
    | (.idle,rs) => flush [] rs rear.reverse
    | result => result
  (q,rs.reverse)

theorem Drain.order {todo out tail} (h : Drain todo out tail) :
    out.map Prod.fst ++ tail.map Request.id = todo.map Request.id := by
  induction h with
  | done | pause => rfl
  | next _ ih | raise _ ih =>
    rw [List.map_cons,List.cons_append,ih]
    rfl

theorem Drain.unique {todo out tail ys rest} (left : Drain todo out tail) (right : Drain todo ys rest) :
    out = ys ∧ tail = rest := by
  induction left generalizing ys rest with
  | done | pause => cases right; exact ⟨rfl,rfl⟩
  | next _ ih | raise _ ih =>
    cases right
    rename_i step
    obtain ⟨rfl,rfl⟩ := ih step
    exact ⟨rfl,rfl⟩

end JsProof.Test262.AsyncGeneratorDrain
