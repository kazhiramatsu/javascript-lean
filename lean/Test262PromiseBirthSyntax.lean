import Test262PromiseSurfaceAccess
import Test262WriteSyntax
import ObjectDefineOwn
import ObjectRules

/-!
Constructor requests keep the syntactic call site and executor separately. The ordinary executor can be empty, capture its own this, or save references to either of its first two arguments in each binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
abbrev V := Objects.Value
abbrev World := GeneratorMeta.World
abbrev Memory := PromiseMethod.World
abbrev Modes := Destructuring.Write.Modes
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := PromiseMethod.lexAll

inductive Site where
  | direct | nullThis | prior | native | bound
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Executor where
  | absent
  | primitive (v : Values.Datum)
  | object
  | empty
  | receiver
  | save (resolveSecond rejectSecond : Bool)
  deriving Repr, Lean.ToExpr

def Executor.callable : Executor → Bool
  | .absent | .primitive _ | .object => false
  | _ => true

inductive Error where
  | typeError | testError
  deriving Repr, DecidableEq, Lean.ToExpr

structure Request where
  site : Site
  executor : Executor
  deriving Repr, Lean.ToExpr

structure Action where
  request : Request
  expected : Option Error
  deriving Repr, Lean.ToExpr

inductive Term where
  | literal (value : Values.Datum)
  | receiver
  | globalThis
  | callback (reject : Bool)
  | count
  | kind (ofTerm : Term)
  | arity (ofTerm : Term)
  deriving Repr, Lean.ToExpr

structure Check where
  different : Bool
  left : Term
  right : Term
  deriving Repr, Lean.ToExpr

structure Program where
  poisoned : Bool := false
  code : List Action
  checks : List Check := []
  deriving Repr, Lean.ToExpr

end JsProof.Test262.PromiseBirth
