import Test262AsyncGeneratorQueueSyntax
import Test262AsyncEdgeComplete

/-!
A request starts, resumes, or directly closes the generator. An ordinary next after the first yield executes the following throw. An abrupt resume skips that statement. A suspended finally remembers the incoming completion. Its own abrupt exit replaces the remembered one. The catch assertion records the actual exception before the next Await.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
open Async (Outcome)

-- Error and iterator-result objects use disjoint slots indexed by the
-- fresh promise id allocated for the method invocation. A saved Error
-- has id 0. The lone external promise, when present, has promise id 0.
def Reason.value (id : Nat) : Reason → Async.Value
  | .saved => .object 0
  | .promise => .promise 0
  | .fresh _ => .object (2*id+1)

inductive Response where
  | item (v : Async.Value) (done : Bool)
  | reject (e : Async.Value)
  deriving Repr, DecidableEq

def Response.result (id : Nat) : Response → Outcome
  | .item .. => .fulfilled (.object (2*id+2))
  | .reject e => .rejected e

theorem Response.supported (id : Nat) (r : Response) : (r.result id).supported = true := by
  cases r <;> rfl

def Expectation.response : Expectation → Response
  | .item v done => .item (.scalar v) done
  | .rejection true => .reject (.promise 0)
  | .rejection false => .reject (.object 0)

inductive Exit where
  | ret (v : Async.Value)
  | raise (e : Async.Value)
  deriving Repr

def Exit.response : Exit → Response
  | .ret v => .item v true
  | .raise e => .reject e

def Exit.received : Outcome → Exit
  | .fulfilled v => .ret v
  | .rejected e => .raise e

inductive Cursor where
  | start (body : SourceBody)
  | body (handler : Cleanup)
  | cleanup (saved : Exit)
  | completed
  deriving Repr

inductive Operand where
  | scalar (v : Values.Datum)
  | external
  deriving Repr

inductive Continuation where
  | yielding (afterYield : Cursor)
  | unwrap (handler : Cleanup)
  | finish
  deriving Repr

inductive Command where
  | answer (cursor : Cursor) (result : Response)
  | pause (source : Operand) (continuation : Continuation)
  deriving Repr

structure Step where
  command : Command
  caught : Option Async.Value := none
  deriving Repr

def finish (exit : Exit) : Step := ⟨.answer .completed exit.response,none⟩

def handle (id : Nat) : Cleanup → Exit → Step
  | .propagate,out => finish out
  | .recover _,.ret v => finish (.ret v)
  | .recover result,.raise e =>
    if e.same (.object 0) then ⟨.pause (.scalar result) .finish,some e⟩
    else ⟨.answer .completed (.reject (.testError (2*id+1))),some e⟩
  | .yielding result,out => ⟨.pause (.scalar result) (.yielding (.cleanup out)),none⟩
  | .returning result,_ => ⟨.pause (.scalar result) .finish,none⟩
  | .throwing,_ => finish (.raise (.object 0))

def Cursor.fail (id : Nat) (e : Async.Value) : Cursor → Step
  | .body handler => handle id handler (.raise e)
  | _ => finish (.raise e)

def Cursor.advance (id : Nat) : Cursor → Step
  | .start .empty | .completed => finish (.ret Async.undef)
  | .start .trap => finish (.raise (.testError (2*id)))
  | .start (.one first handler) => ⟨.pause (.scalar first) (.yielding (.body handler)),none⟩
  | .body handler => handle id handler (.raise (.testError (2*id)))
  | .cleanup saved => finish saved

def Cursor.returning : Cursor → Continuation
  | .body handler => .unwrap handler
  | _ => .finish

def beginRequest (id : Nat) (atPoint : Cursor) : Request → Step
  | .next => atPoint.advance id
  | .ret arg => ⟨.pause (.scalar arg) atPoint.returning,none⟩
  | .wait => ⟨.pause .external atPoint.returning,none⟩
  | .raise reason => atPoint.fail id (reason.value id)

def resume (id : Nat) : Continuation → Outcome → Step
  | .yielding afterYield,.fulfilled v => ⟨.answer afterYield (.item v false),none⟩
  | .yielding afterYield,.rejected e => afterYield.fail id e
  | .unwrap handler,r => handle id handler (Exit.received r)
  | .finish,r => finish (Exit.received r)

end JsProof.Test262.AsyncGeneratorQueue
