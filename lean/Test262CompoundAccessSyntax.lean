import ObjectCompoundProperty
import Test262Compound

/-!
Three observations of computed references. A thunk in brackets may
throw before GetValue. A user-defined toString may throw or count
conversion. A pair of increment calls distinguishes key evaluation,
short circuit, RHS evaluation and writing the original index.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundAccess
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator)
open Objects.Compound.Property (Hooks Expression)
abbrev Tokens := Compound.Tokens

inductive ErrorKind where
  | dummy | harness
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expected where
  | dummy | typeError
  deriving Repr, Lean.ToExpr

inductive Base where
  | null | undef | object
  deriving Repr, Lean.ToExpr

inductive KeyExpression where
  | call (error : ErrorKind)
  | object (error : ErrorKind)
  deriving Repr, Lean.ToExpr

structure Trial where
  expected : Expected
  base : Base
  property : KeyExpression
  op : Operator
  rhs : ErrorKind
  deriving Repr, Lean.ToExpr

structure Observation where
  op : Operator
  result : V
  index : Nat
  stored : V
  count : V
  deriving Repr, Lean.ToExpr

structure Repetition where
  initial : Nat
  first : Observation
  index : Nat
  value : V
  second : Observation
  deriving Repr, Lean.ToExpr

structure ConversionTrial where
  initial : Nat
  key : Text
  before : Option V
  op : Operator
  rhs : V
  count : V
  stored : V
  deriving Repr, Lean.ToExpr

inductive Program where
  | errors (trials : List Trial) (repeatTest : Option Repetition)
  | conversion (trial : ConversionTrial)
  deriving Repr, Lean.ToExpr
end JsProof.Test262.CompoundAccess
