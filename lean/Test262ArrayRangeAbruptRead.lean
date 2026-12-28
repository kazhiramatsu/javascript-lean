import Test262ArrayRangeAbruptSyntax

/-!
Read the complete assert.throws callback, including any explicit receiver.
Only a closing brace and the script end may omit a final semicolon here.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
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

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

namespace Read

def moving (t : Tokens) : Option Program := do
  let ((field,n),t) ← details "o" t
  let (effect,t) ← (proxy t <|> descriptor "o" t)
  let x := match effect with
    | .trap .. => "p"
    | .define .. => "o"
  let (err,t) ← error t
  let (toIndex,t) ← small (← take (method "copyWithin" ++ [.word x,.comma]) t)
  let (fromIndex,t) ← small (← take [.comma] t)
  let [] ← endRaises (← take [.rp] t) | none
  return .moving ⟨⟨field,n,effect⟩,toIndex,fromIndex,err⟩

def freeze (x : String) : Parts :=
  [.word "Object",.dot,.word "freeze",.lp,.word x,.rp,.semi,.word x,.dot]

def filling (t : Tokens) : Option Program := do
  let t ← take (binding "a1" ++ [.lb,.rb,.semi] ++ freeze "a1" ++ [.word "fill",.lp]) t
  let (v,t) ← value t
  let ((field,n),t) ← details "a2" (← take [.rp,.semi] t)
  let (effect,t) ← descriptor "a2" t
  let (err,t) ← error t
  let [] ← endRaises (← take (method "fill" ++ [.word "a2",.rp]) t) | none
  return .filling v ⟨field,n,effect⟩ err

def reverse (t : Tokens) : Option Program := do
  let (v,t) ← value (← take [.word "let",.word "a",.eq,.lb] t)
  let [] ← take ([.rb,.semi] ++ freeze "a" ++ [.word "reverse",.lp,.rp,.semi]) t | none
  return .reverse v

def prepend (t : Tokens) : Option Program := do
  let (v,t) ← value (← take (raises "TypeError" ++ method "unshift" ++
    [.lc,.word "get",.decimal 0,.lp,.rp,.lc,.rc,.rc,.comma]) t)
  let t ← take [.rp] t
  let t ← take [.rc] ((take [.semi] t).getD t)
  let t ← if let some t := take [.comma] t then do
    let (_,t) ← text t
    pure t
    else some t
  let t ← take [.rp] t
  guard (t.isEmpty || (take [.semi] t).any List.isEmpty)
  return .prepend v

end Read

def parse (t : Tokens) := Read.moving t <|> Read.filling t <|> Read.reverse t <|> Read.prepend t
end JsProof.Test262.ArrayRangeAbrupt
