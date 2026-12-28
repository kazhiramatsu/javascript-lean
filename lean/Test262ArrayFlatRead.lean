import Test262ArrayFlatSyntax

/-!
Require the complete statement sequence. `.call()` has an undefined receiver,
and `.bind(receiver)()` forwards no partial arguments in this grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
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

namespace Read

def selected : Reader Bool
  | ⟨.word "flat",_,_⟩::t => some (false,t)
  | ⟨.word "flatMap",_,_⟩::t => some (true,t)
  | _ => none

def first (mapped : Bool) : Reader First := fun t => do
  if mapped then
    if let some (body,u) := mapperBody t then return (.mapper body,u)
  let (v,t) ← atom t
  return (.plain v,t)

def call (base : Term) (mapped : Bool) : Reader Call := fun t => do
  let missing := Term.datum .undef
  if let some u := take [.dot,.word "bind",.lp] t then
    let (x,u) ← atom u
    return (⟨base,.bound x,mapped,.plain missing,missing⟩,← take [.rp,.lp,.rp] u)
  if let some u := take [.dot,.word "call",.lp] t then
    if let some u := take [.rp] u then return (⟨base,.call missing,mapped,.plain missing,missing⟩,u)
    let (x,u) ← atom u
    if let some u := take [.rp] u then return (⟨base,.call x,mapped,.plain missing,missing⟩,u)
    let (f,u) ← first mapped (← take [.comma] u)
    return (⟨base,.call x,mapped,f,missing⟩,← take [.rp] u)
  let t ← take [.lp] t
  if let some t := take [.rp] t then return (⟨base,.direct,mapped,.plain missing,missing⟩,t)
  let (f,t) ← first mapped t
  if let some t := take [.comma] t then
    guard mapped
    let (v,t) ← atom t
    return (⟨base,.direct,mapped,f,v⟩,← take [.rp] t)
  return (⟨base,.direct,mapped,f,missing⟩,← take [.rp] t)

def expr : Reader Expr := fun t => do
  let (x,t) ← atom t
  if let some u := take [.dot] t then
    if let some u := take [.word "length"] u then
      let .variable name := x | none
      return (.read name none,u)
    let (mapped,u) ← selected u
    let (c,u) ← call x mapped u
    return (.invoke c,u)
  if let some u := take [.lb] t then
    let .variable name := x | none
    let (i,u) ← small u
    return (.read name (some i),← take [.rb] u)
  return (.literal x,t)

def invocation : Reader Call := fun t => do
  let (.invoke c,t) ← expr t | none
  return (c,t)

def checking : Reader Step := fun t => do
  if let some u := take (same ++ [.word "typeof",.word "Array",.dot,.word "prototype",.dot]) t then
    let (mapped,u) ← selected u
    let (want,u) ← text (← take [.comma] u)
    return (.method mapped want,← endAssertion u)
  if let some u := take same t then
    let (x,u) ← expr u
    let (y,u) ← expr (← take [.comma] u)
    if let some tail := endAssertion u then return (.same x y,tail)
    let (_,u) ← text (← take [.comma] u)
    let [] ← take [.rp] u | none
    return (.same x y,[])
  if let some u := take ArrayCopy.Read.compare t then
    let (x,u) ← expr u
    let (y,u) ← expr (← take [.comma] u)
    return (.compare x y,← endAssertion u)
  if let some u := take (raises "TypeError") t then
    let (c,u) ← invocation u
    return (.throws false c,← endRaises u)
  let (c,u) ← invocation (← take (raises "Test262Error") t)
  return (.throws true c,← endRaises u)

def write (fresh : Bool) : Reader Step := fun t => do
  let (name,t) ← localName t
  if fresh then
    if (take [.semi] t).isSome then return (.write true name (.literal (.datum .undef)),t)
  let (x,t) ← expr (← take [.eq] t)
  return (.write fresh name x,t)

def statement : Reader (List Step) := fun t => do
  if let some u := take [.word "var"] t then
    let (x,u) ← write true u
    if let some u := take [.comma] u then
      let (y,u) ← write true u
      return ([x,y],← endLine u)
    return ([x],← endLine u)
  if let some (x,u) := write false t then return ([x],← endLine u)
  if let some (x,u) := checking t then return ([x],u)
  let (c,t) ← invocation t
  return ([.discard c],← endLine t)

def several : Nat → Tokens → Option (List Step)
  | _,[] => some []
  | 0,_::_ => none
  | n+1,a::t => do
    let (xs,t) ← statement (a::t)
    let ys ← several n t
    return xs ++ ys

def aliasFn (t : Tokens) : Option Tokens := do
  let u ← take [.word "function",.word "getArgumentsObject",.lp,.rp,.lc] t
  take [.word "arguments",.semi,.rc] (← returned u)

end Read

def parse (t : Tokens) : Option Program := do
  let f := Read.aliasFn t
  let steps ← Read.several 40 (f.getD t)
  guard (!steps.isEmpty)
  return ⟨f.isSome,steps⟩
end JsProof.Test262.ArrayFlat
