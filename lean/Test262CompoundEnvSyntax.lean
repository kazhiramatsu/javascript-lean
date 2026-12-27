import ObjectCompoundEnv
import Test262Compound

/-!
A deleting getter under with, a strict function using a disappearing
object binding, or sloppy direct eval introducing a fresh variable.
The reader fixes the names and accepts no other declarations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator Binary)
open Objects.Compound.Env (Record Context)
abbrev Tokens := Compound.Tokens

inductive Outer where
  | global | local | nested
  deriving Repr, Lean.ToExpr

structure Update where
  old : V
  op : Binary
  rhs : V
  deriving Repr, Lean.ToExpr

structure Recreate where
  outer : Outer
  original : V
  update : Update
  expectedInner : V
  expectedOuter : V
  deriving Repr, Lean.ToExpr

structure Deleted where
  withScope : Bool
  count : Nat
  update : Update
  expected : V
  deriving Repr, Lean.ToExpr

structure Shadow where
  update : Update
  source : Text
  expectedInner : V
  expectedOuter : V
  deriving Repr, Lean.ToExpr

inductive Program where
  | recreate (trial : Recreate)
  | deleted (trial : Deleted)
  | shadow (trial : Shadow)
  deriving Repr, Lean.ToExpr
end JsProof.Test262.CompoundEnv
