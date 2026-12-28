import Test262ArrayConcatProtoSyntax

/-!
Read the source order of the comparison operands, comma-separated
assignments and every explicit delete. Automatic semicolon insertion is
limited to a line break before the first assert after a function body.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open Defaults (Formal arity)

namespace Read

def head : Parts := [.lb,.rb,.dot,.word "concat",.lp]

def call (kind : Kind) : Reader (Option Literal) := fun t => do
  if let some t := take [.word kind.name,.rp] t then return (none,t)
  let (x,t) ← literal kind t
  return (some x,← take [.rp] t)

def comparison (kind : Kind) : Reader Check := fun t => do
  let t ← take ArrayCopy.Read.compare t
  if let some t := take head t then
    let (arg,t) ← call kind t
    let (xs,t) ← answer kind 15 (← take [.comma,.lb] t)
    return (⟨arg,false,xs⟩,← endAssertion t)
  let (xs,t) ← answer kind 15 (← take [.lb] t)
  let (arg,t) ← call kind (← take (.comma::head) t)
  return (⟨arg,true,xs⟩,← endAssertion t)

def assignment (kind : Kind) : Nat → Reader (List Step)
  | 0,_ => none
  | n+1,t => do
    let (r,t) ← reference kind t
    let (v,t) ← value (← take [.eq] t)
    if let some t := take [.semi] t then return ([.write r v],t)
    let (later,t) ← assignment kind n (← take [.comma] t)
    return (.write r v::later,t)

def edits (kind : Kind) : Nat → Tokens → Option (List Step)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.word "delete"] t then
      let (r,t) ← reference kind t
      return .erase r :: (← edits kind n (← take [.semi] t))
    if let some (c,t) := comparison kind t then return .test c :: (← edits kind n t)
    let (steps,t) ← assignment kind 14 t
    return steps ++ (← edits kind n t)

def after : Kind → Tokens → Option Tokens
  | _,⟨.semi,_,_⟩::t => some t
  | .functionObject,a@⟨.word "assert",_,true⟩::t => some (a::t)
  | _,_ => none

def program (kind : Kind) (ts : Tokens) : Option Program := do
  let (subject,t) ← literal kind (← take (binding kind.name) ts)
  return ⟨subject,← edits kind 30 (← after kind t)⟩

end Read

def parse (ts : Tokens) := Read.program .functionObject ts <|> Read.program .regexp ts
end JsProof.Test262.ArrayConcatProto
