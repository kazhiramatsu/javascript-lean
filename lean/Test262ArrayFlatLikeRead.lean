import Test262ArrayFlatLikeSyntax

/-!
Reject duplicate keys and preserve all return and throw boundaries. String
messages on poison accessors are returned as abrupt values by the machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatLike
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

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

namespace Read

def stringError : Reader Text := fun t => do
  let (msg,t) ← text (← ArrayCopy.Read.noThrowLine t)
  return (msg,← take [.rc] t <|> take [.semi,.rc] t)

def width : Reader Width := fun t => do
  if let some u := take [.word "length",.colon] t then
    if let some v := take [.word "undefined"] u then return (.missing,v)
    let (n,t) ← small u
    return (.known n,t)
  let t ← take [.word "get",.word "length",.lp,.rp,.lc,.word "if",.lp,.bang,.word "called",
    .rp,.lc,.word "called",.eq,.word "true",.semi] t
  let (n,t) ← small (← returned t)
  let (msg,t) ← stringError (← take [.semi,.rc,.word "else",.lc] t)
  return (.once n msg,← take [.rc] t)

def index : Reader Nat := fun t => do
  if let some u := take [.lb] t then
    let (i,u) ← small u
    return (i,← take [.rb] u)
  small t

def fields (item : Record) (keys : List Nat) : Nat → Reader Record
  | 0,_ => none
  | fuel+1,t => do
    if let some t := take [.rc] t then return (item,t)
    let t ← take [.comma] t
    if let some t := take [.rc] t then return (item,t)
    if let some t := take [.word "get"] t then
      let (i,t) ← small t
      guard (decide (i < Arrays.maxLength) && !(keys.contains i) && item.poison.isNone)
      let (msg,t) ← stringError (← take [.lp,.rp,.lc] t)
      return ← fields {item with poison:=some (i,msg)} (i::keys) fuel t
    let (i,t) ← index t
    guard (decide (i < Arrays.maxLength) && !(keys.contains i))
    let (n,t) ← number (← take [.colon] t)
    fields {item with entries:=item.entries ++ [(i,n)]} (i::keys) fuel t

def result (t : Tokens) : Option (Term × Tokens) := do
  let (want,t) ← arrayTerm (← take (ArrayCopy.Read.compare ++ [.word "actual",.comma]) t)
  let t ← equal [.word "Object",.dot,.word "getPrototypeOf",.lp,.word "actual",.rp]
    [.word "Array",.dot,.word "prototype"] (← endAssertion t)
  return (want,t)

def attempt : Reader Attempt := fun t => do
  let (declaration,t) ← match take (binding "called") t with
    | none => some (none,t)
    | some u => do
      let (b,u) ← bool u
      pure (some b,← take [.semi] u)
  let (len,t) ← width (← take [.word "a",.eq,.lc] t)
  let (item,t) ← fields ⟨len,[],none⟩ [] 10 t
  let t ← take ([.semi,.word "actual",.eq] ++ call "a" "fn" ++ [.semi]) t
  let (want,t) ← result t
  return (⟨declaration,item,want⟩,t)

def success (ts : Tokens) : Option Program := do
  let (fn,t) ← mapper ts
  let t ← take [.word "var",.word "a",.semi,.word "var",.word "actual",.semi] t
  let (items,[]) ← series attempt t | none
  return .sparse fn items

end Read

def parse (ts : Tokens) := Read.failures ts <|> Read.success ts
end JsProof.Test262.ArrayFlatLike
