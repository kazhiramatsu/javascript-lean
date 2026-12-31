import Test262FunctionProxyMetadataEvents

/-! An ordinary function and a separate binding for successive bound wrappers. An earlier wrapper is unreachable from this part of the script until the first assignment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionProxyMetadata
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.BoundMetadata (Slot)
open BoundProperties (lengthKey nameKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight)

structure Frame where
  heap : Store
  target : ObjectId
  bound : Option ObjectId

def fresh (h : Store) (prev : Option ObjectId) (s : String) (n : Nat) : Frame :=
  let (i,t) := FunctionNew.ordinary h s n
  ⟨t,i,prev⟩

def initial := fresh ⟨base,()⟩ none "fun" 0
def replacement (f : Frame) := fresh f.heap f.bound "f" 1

theorem rest_arity (f : Frame) :
    let next := replacement f
    next.heap.node next.target =
      some (FunctionNew.ordinaryFunction "f" 1 f.heap.nodes.length) :=
  (FunctionNew.pair f.heap "f" 1).2.2.2.2.1

inductive Action where
  | edit (field : Slot) (value : Datum)
  | rebind
  | renew
  | assertion (bound : Bool) (field : Slot) (v : Datum)
  deriving Lean.ToExpr

def subject (f : Frame) (bound : Bool) := if bound then f.bound else some f.target

def applyBind (f : Frame) : Option Frame := do
  let (.normal (.object id),g) ← Objects.get FunctionSurface.call f.heap f.target
    (key "bind") (.object f.target) 4 | none
  guard (decide (id = 2))
  let (.normal i,t) ← Objects.BoundMetadata.bind FunctionSurface.call f.target 0 g | none
  return ⟨t,f.target,some i⟩

end JsProof.Test262.FunctionProxyMetadata
