import Test262TypedViewPlan

/-! The helper arity, layout and sequence of operations are shared by the reader and evaluator. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedDefineSeries
open TypedViewPlan

inductive Response where
  | normal | typeError | rangeError
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Command where
  | change (size : Nat)
  | observe (expected : List Nat)
  | put (slot : Slot) (index value : Nat) (expected : Response)
  deriving Repr, Lean.ToExpr

structure Context where
  many : Bool
  layout : Layout
  deriving Repr, Lean.ToExpr

structure Program where
  context : Context
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.TypedDefineSeries
