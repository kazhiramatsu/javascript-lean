import Test262ArrayFlatSpeciesSyntax

/-!
Parse the actual counter initialization and every observation in order.
A constructor checks new.target and the allocation length before incrementing.
The property helper's full set of required data attributes is mandatory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatSpecies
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
open ArrayFlat (Term Reply Reads)
open ArrayFlat.Read (atom)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment increased)

namespace Read

def attempt (fresh : Bool) : Reader Getter := fun t => do
  let (start,t) ← initial "called" fresh t
  let (body,t) ← getter t
  if let .constructor := body then none
  let (expect,t) ← match failure "arr" t with
    | some (error,t) => some (Expected.fails error,t)
    | none => do
      let (xs,t) ← normal "arr" false t
      pure (Expected.array xs,t)
  let (count,t) ← finalCount "called" t
  return (⟨start,body,expect,count⟩,t)

def gets (items : Term) (t : Tokens) : Option Program := do
  let t ← take (constructor "arr" ++ [.lc,.rc,.semi]) t
  let (want,t) ← normal "arr" true t
  let (first,t) ← attempt true t
  let (more,[]) ← ArrayIncludes.Read.several (attempt false) 14 t | none
  return .getters items want (first::more)

def descriptor : Reader (Text × Nat) := fun t => do
  let (name,t) ← text (← take [.word "verifyProperty",.lp,.word "actual",.comma] t)
  let (n,t) ← small (← take [.comma,.lc,.word "configurable",.colon,.word "true",.comma,
    .word "writable",.colon,.word "true",.comma,.word "enumerable",.colon,.word "true",.comma,
    .word "value",.colon] t)
  return ((name,n),← take [.rc,.rp,.semi] t)

def checks (ts : Tokens) : Option (Bool × List (Text × Nat)) := do
  let (has,t) ← bool (← take (same ++ [.word "Object",.dot,.word "prototype",.dot,
    .word "hasOwnProperty",.dot,.word "call",.lp,.word "actual",.comma,
    .str (ascii "length"),.rp,.comma]) ts)
  let (ds,[]) ← series descriptor (← endAssertion t) | none
  return (has,ds)

def construct (items : Term) (ts : Tokens) : Option Program := do
  let (start,t) ← initial "called" true ts
  let (other,t) ← initial "ctorCalled" true t
  let t ← take [.word "function",.word "ctor",.lp,.word "len",.rp,.lc] t
  let t ← equal [.word "new",.dot,.word "target"] [.word "ctor"] t
  let (len,t) ← finalCount "len" t
  let t ← ArrayOrder.Read.post "++" (← take [.word "ctorCalled"] t)
  let bad := ArrayCopy.Read.noThrowLine t
  let t ← match bad with
    | some u => take [.word "new",.word "Test262Error",.lp,.rp,.semi,.rc] u
    | none => take [.rc] t
  let (.constructor,t) ← getter t | none
  if let some (true,u) := failure "arr" t then
    let (calls,u) ← finalCount "called" u
    let (made,[]) ← finalCount "ctorCalled" u | none
    return .custom items ⟨start,other,len,bad.isSome,calls,made,none⟩
  let t ← take (binding "actual" ++ call "arr" ++ [.semi,.word "assert",.lp,
    .word "actual",.word "instanceof",.word "ctor"]) t
  let (calls,t) ← finalCount "called" (← endAssertion t)
  let (made,t) ← finalCount "ctorCalled" t
  return .custom items ⟨start,other,len,bad.isSome,calls,made,some (← checks t)⟩

end Read

def parse (ts : Tokens) : Option Program := do
  let t ← Read.preface ts
  if let some p := Read.primitive t then return p
  let (items,t) ← Read.method t
  Read.gets items t <|> Read.construct items t
end JsProof.Test262.ArrayFlatSpecies
