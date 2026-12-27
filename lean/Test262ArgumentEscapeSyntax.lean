import Test262ArgumentProbe
import Test262FrameScan
import Test262ArgumentsCaller

/-! Two callers of an empty-parameter function that returns its own
arguments binding. Global names are resolved statically. Each comparison
retains the actual argument list, index and expected value from the source. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentEscape
open Objects DescriptorScripts

open Values

structure Loop where
  start : Nat
  stop : Nat
  actuals : List Nat
  deriving Repr, Lean.ToExpr

structure Construction where
  marker : Text
  sizeArgs : List Nat
  expectedSize : Nat
  readArgs : List Nat
  index : Nat
  wanted : Nat
  keptArgs : List Nat
  deleted : Nat
  queried : Nat
  unexpected : Nat
  deriving Repr, Lean.ToExpr

inductive Program where
  | loop (p : Loop)
  | construct (p : Construction)
  deriving Repr, Lean.ToExpr

def num (n : Nat) : V := .primitive (.number (.ofNat n))
def values (args : List Nat) : List V := args.map num

def lexAll := FrameScan.lexAll

end JsProof.Test262.ArgumentEscape
