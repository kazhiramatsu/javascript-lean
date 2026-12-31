import ObjectBoundTransportRules
import ObjectFunctionSurface
import Test262FunctionNewRealm
import Test262BoundMetadataSyntax
import Test262PropertyHelper
import Test262FunctionHeritageRead

/-! Function.prototype.bind.call on a live proxy. The target is a fresh anonymous ordinary function. Both traps are distinct own callable methods. -/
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

structure Traps where
  expectedKey : Text
  report : Datum
  length : Datum
  name : Datum
  deriving Lean.ToExpr

inductive Event where
  | proto | describe | readLength | readName
  deriving DecidableEq

abbrev History := Heap (List Event)
def record (h : History) (e : Event) := {h with extra := h.extra ++ [e]}
def noCall {S} : Calls S := fun _ _ _ h => (.typeError,h)

def own (s : String) (i : Nat) := (key s,Descriptor.fresh (.object i))

def fp : Object := {prototype:=some 0,properties:=[
  (key "bind",FunctionSurface.intrinsic 2),(key "call",FunctionSurface.intrinsic 3)]}
def fn : Object := {prototype:=some 1}
def ctor : Object := {prototype:=some 1,properties:=[
  (key "prototype",.data (.object 1) false false false)]}
def base : List Object := [{},fp,fn,fn,ctor]

def globals : History := ⟨base,[]⟩
def newTarget := FunctionNew.ordinary globals "" 0

def handler : Object :=
  {prototype:=some 0,properties:=[own "getOwnPropertyDescriptor" 8,own "get" 9]}

def world : History := ⟨newTarget.2.nodes ++ [handler,fn,fn,{}],[]⟩

def proxies : Proxies.Forward.Links (List Event) := fun _ i =>
  if i = 10 then .live 6 7 else .ordinary

def ordinaryCallable (i : Nat) := decide (1 ≤ i ∧ i ≤ 9 ∧ i ≠ 5 ∧ i ≠ 7)

def eligible (h : History) (i : ObjectId) :=
  match proxies h i with
  | .ordinary => ordinaryCallable i
  | .live t _ => ordinaryCallable t
  | .revoked => false

def picked (i : Nat) (s : String) (j : Nat) :=
  Get noCall world i (key s) (.object i) 4 (.normal (.object j),world)

theorem borrowed :
    newTarget.1 = 6 ∧ newTarget.2.node 6 = some (FunctionNew.ordinaryFunction "" 0 5) ∧
    eligible world 10 = ordinaryCallable 6 ∧ eligible world 10 = true ∧
    picked 4 "prototype" 1 ∧ picked 1 "bind" 2 ∧ picked 2 "call" 3 ∧
    picked 7 "getOwnPropertyDescriptor" 8 ∧ picked 7 "get" 9 :=
  ⟨rfl,rfl,rfl,rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,get_iff.mpr rfl⟩

end JsProof.Test262.FunctionProxyMetadata
