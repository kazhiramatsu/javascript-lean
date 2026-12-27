import Test262AsyncGeneratorQueueRequest
import Test262AsyncGeneratorQueueClient

/-!
Three submitted next requests and two yields. Reactions can be installed in a different order from the requests. An asyncTest client has a distinct entry point so a missing harness include cannot be ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
open Values
abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll
abbrev Response := AsyncGeneratorQueue.Response

structure Pair where
  first : Datum
  second : Datum
  deriving Repr, Lean.ToExpr

inductive Producer where
  | literal (values : Pair)
  | deferred
  deriving Repr, Lean.ToExpr

inductive Item where
  | first | second | third
  deriving Repr, Lean.ToExpr

structure Fields where
  order : Datum
  value : Datum
  done : Bool
  deriving Repr, Lean.ToExpr

structure Watch where
  item : Item
  expected : Fields
  deriving Repr, Lean.ToExpr

structure Selection where
  item : Item
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Triple (α : Type) where
  first : α
  second : α
  third : α
  deriving Repr, Lean.ToExpr

inductive Program where
  | joined (source : Producer) (handlers : Triple Watch)
  | nested (yields : Pair) (callbacks : Triple Fields)
  | waiting (initial incremented : Datum) (gets : Triple Selection)
  deriving Repr, Lean.ToExpr

def Program.helper : Program → Bool
  | .waiting .. => true
  | _ => false

end JsProof.Test262.AsyncGeneratorRequests
