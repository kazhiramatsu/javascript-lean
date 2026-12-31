import Test262FunctionBoundFactoryIterate

/-! The iterable route supplies no arguments to construction. The fallback allocates an empty array. A constructible receiver lies outside this projection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBoundFactory
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open ClassDefinition (Callable Constructible)
open Iteration
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

def context : Iteration.ArrayFrom.Context where
  constructor := receiver
  items := .object 6
  symbol := identifier

def fromOps (enabled : Bool) : Iteration.ArrayFrom.Ops Session where
  hooks := hooks
  length := Iteration.ArrayFrom.lengthOf hooks
  construct h c size := do
    guard (c = receiver ∧ size = none ∧ enabled = false)
    Iteration.ArrayFrom.arrayTarget 1 h size
  define := Iteration.ArrayFrom.arrayDefine
  finish := Iteration.ArrayFrom.arrayLength

def ofOps (enabled : Bool) : Iteration.ArrayOf.Ops Session where
  isConstructor _ c := decide (c = receiver) && enabled
  construct _ _ _ := none
  create h n := Iteration.ArrayFrom.arrayTarget 1 h (some n)
  define := Iteration.ArrayFrom.arrayDefine
  finish := Iteration.ArrayFrom.arrayLength

theorem from_default (h : Memory) :
    (fromOps false).construct h receiver none =
      some (.normal h.nodes.length,(h.allocate (Arrays.build (some 1) 0 [])).2) := rfl

theorem of_default (h : Memory) (n : Nat) (small : n ≤ Arrays.maxLength) :
    Iteration.ArrayOf.route (ofOps false) h receiver n =
      (.create,some (.normal h.nodes.length,(h.allocate (Arrays.build (some 1) n [])).2)) := by
  change (_,Iteration.ArrayFrom.arrayTarget _ _ (some n)) = _
  rw [Iteration.ArrayFrom.arrayTarget]
  simp only [Option.getD_some,decide_eq_true small]
  rfl

end JsProof.Test262.FunctionBoundFactory
