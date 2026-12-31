import Test262FunctionBoundFactoryProxy

/-! The outer for-of receives the three distinct wrappers in source order. Indexed reads use an own-data projection since none can be inherited or missing. -/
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

def family := [Layer.bound,.proxyBound,.boundProxy]
def elements := family.map (fun k => Value.object k.id)
def objects := ArrayJoin.Dense.array id elements
def loopHeap := (ready.allocate objects).2

def Traversed :=
  ∃ z, Indexed.Collected (Indexed.plain ⟨0,0⟩) (Indexed.start loopHeap 14 .value) elements z ∧
    z.heap.node 14 = some objects ∧ z.cursor.source = none

theorem traversed : Traversed :=
  Indexed.Literal.dense ⟨0,0⟩ (h:=loopHeap) (a:=14) (xs:=elements) (by rfl') (by decide)

structure Example where
  input : List Nat
  expected : List Nat
  deriving Lean.ToExpr

structure Program where
  fromArgs : Example
  ofArgs : Example
  typeError : Bool
  deriving Lean.ToExpr

end JsProof.Test262.FunctionBoundFactory
