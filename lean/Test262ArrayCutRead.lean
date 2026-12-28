import Test262ArrayCutSyntax

/-!
The no-argument splice receiver reads its length via an accessor and
records the ultimate write through another accessor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

namespace Read

def getCount := "getCallCount"
def setCount := "setCallCount"
def capture := "lengthValue"

def add (x : String) : Parts := [.word x,.word "+=",.decimal 1,.semi]

def trace (t : Tokens) : Option Program := do
  let (gets,t) ← small (← take (binding getCount) t)
  let (sets,t) ← small (← take [.comma,.word setCount,.eq] t)
  let t ← take ([.semi,.word "var",.word capture,.semi] ++ binding "obj" ++
    getter ++ add getCount) t
  let (v,t) ← value (← returned t)
  let t ← take ([.semi,.rc,.comma,.word "set",.word "length",.lp,.word "v",.rp,.lc] ++
    add setCount ++ [.word capture,.eq,.word "v",.semi,.rc,.rc,.semi] ++
    method "splice" ++ [.dot,.word "call",.lp,.word "obj",.rp,.semi]) t
  let (g,t) ← IteratorBuild.Read.expected [.word getCount] t
  let (s,t) ← IteratorBuild.Read.expected [.word setCount] t
  let (n,[]) ← IteratorBuild.Read.expected [.word capture] t | none
  return .trace ⟨gets,sets,v,g,s,n⟩

end Read

def parse (t : Tokens) := Read.slice t <|> Read.insert t <|> Read.trace t
end JsProof.Test262.ArrayCut
