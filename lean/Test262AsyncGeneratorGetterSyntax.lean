import Test262AsyncGeneratorQueueClient
import Test262AsyncGeneratorQueueRequest

/-!
An own constructor getter is installed on a native promise which has already fulfilled. The three bodies distinguish a return to an unopened generator, a return after awaiting an explicit unblock, and a return at a bare yield inside try/catch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorGetter
open Values
abbrev Tokens := Destructuring.Tokens
abbrev Reader := Destructuring.Reader
abbrev lexAll := Destructuring.lexAll

structure Poison where
  original : Datum
  message : Text
  deriving Repr, Lean.ToExpr

structure Expected where
  value : Datum
  done : Bool
  deriving Repr, Lean.ToExpr

inductive Position where
  | unopened
  | completed (first : Expected)
  | yielding (skipped replacement : Datum) (last : Expected)
  deriving Repr, Lean.ToExpr

structure Program where
  source : Poison
  position : Position
  message : Text
  deriving Repr, Lean.ToExpr

def ascii (s : String) : Text := (bytes s).map Char.toNat

end JsProof.Test262.AsyncGeneratorGetter
