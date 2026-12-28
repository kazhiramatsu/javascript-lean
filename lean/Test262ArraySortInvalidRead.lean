import Test262ArraySortInvalidSyntax

/-!
Both the argument and the message expression must index the vector by
the declared loop variable, in both assertions. Require all three loop
clauses and reject an intervening line terminator in the update.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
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
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

namespace Read

def inputs := "invalidComparators"
def vector : Nat → Reader (List Arg)
  | 0,_ => none
  | n+1,t => do
    let (q,t) ← argument t
    if let some t := take [.rb] t then return ([q],t)
    let (tail,t) ← vector n (← take [.comma] t)
    return (q::tail,t)

def element : Parts := [.word inputs,.lb,.word "i",.rb]

def testTail : Reader Text := fun t => do
  let (msg,t) ← text (← take (element ++ [.rp,.semi,.rc,.comma,.word "String",
    .lp] ++ element ++ [.rp,.plus]) t)
  return (msg,← take [.rp,.semi] t)

def each (t : Tokens) : Option Program := do
  let (message,t) ← poison "getLengthThrow" t
  let (xs,t) ← vector 32 (← take (binding inputs ++ [.lb]) t)
  let ⟨.word "++",_,false⟩::t ← take ([.semi,.word "for",.lp] ++ binding "i" ++
    [.decimal 0,.semi,.word "i",.word "<",.word inputs,.dot,.word "length",.semi,.word "i"]) t
    | none
  let (n,t) ← small (← take ([.rp,.lc] ++ raises "TypeError" ++ [.lb]) t)
  let (a,t) ← testTail (← take [.rb,.dot,.word "toSorted",.lp] t)
  let (b,t) ← testTail (← take (raises "TypeError" ++ [.word "Array",.dot,.word "prototype",
    .dot,.word "toSorted",.dot,.word "call",.lp,.word "getLengthThrow",.comma]) t)
  let [] ← take [.rc] t | none
  return ⟨n,message,.each xs a b⟩

end Read

def parse (t : Tokens) := Read.fixed t <|> Read.each t
end JsProof.Test262.ArraySortInvalid
