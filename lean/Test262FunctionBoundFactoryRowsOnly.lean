import Test262FunctionBoundFactoryLoop

/-! Both array methods act in fresh projected frames. The receiver occupies the same local slot in each frame and only its construction capability can be observed. -/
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

open Keyed.Constructor (nextKey)

structure Session where
  active : Option ObjectId := none
  cursor : Indexed.Cursor := ⟨none,.value,0⟩
  unsupported : Bool := false
abbrev Memory := Heap Session

def identifier := Symbols.Constant.iterator.id
def arrayPrototype :=
  (Arrays.build (some 0) 0 []).put (.symbol identifier) (FunctionSurface.intrinsic 2)
def plainObj : Object := {prototype:=some 0}
def iteratorProto :=
  plainObj.put nextKey (FunctionSurface.intrinsic 3)

def fresh : Memory :=
  ⟨[{},arrayPrototype,plainObj,plainObj,iteratorProto,plainObj],{}⟩

def numeric (xs : List Nat) := xs.map num

def input (xs : List Nat) :=
  (fresh.allocate (Arrays.build (some 1) xs.length ((numeric xs).map some))).2
def receiver := Value.object 5
def layout : Indexed.Layout := ⟨0,1⟩

def unsupported (h : Memory) : Outcome Session V :=
  (.typeError,{h with extra:={h.extra with unsupported:=true}})

def openIterator (h : Memory) : Outcome Session V :=
  let (i,t) := h.allocate {prototype:=some 4}
  (.normal (.object i),{t with extra:={t.extra with active:=some i,cursor:=⟨some 6,.value,0⟩}})

end JsProof.Test262.FunctionBoundFactory
