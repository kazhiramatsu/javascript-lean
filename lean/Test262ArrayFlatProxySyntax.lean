import Test262ArrayFlatSpeciesSyntax
import ObjectProxyHasLaws
import ObjectProxyDispatch

/-!
Two independent proxies with a shared handler. The outer target may contain
references to the inner proxy. Reflect.has ignores the extra parameter,
which is unbound by the two-argument has trap and has value undefined.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatProxy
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
open ArrayFlatSpecies.Read (arrayTerm)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := ArrayFlat.lexAll

inductive Task where
  | flat (n : Nat)
  | identity
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  inner : Term
  outer : Term
  task : Task
  gets : Term
  checks : Term
  deriving Repr, Lean.ToExpr, DecidableEq

namespace Read

def trap (name log : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word name,.colon,.word "function",.lp,.word "t",.comma,.word "p",.comma,
    .word "r",.rp,.lc,.word log,.dot,.word "push",.lp,.word "p",.rp,.semi] t
  take [.word "Reflect",.dot,.word name,.lp,.word "t",.comma,.word "p",.comma,.word "r",
    .rp,.semi,.rc] (← returned t)

def endHandler : Tokens → Option Tokens
  | ⟨.semi,_,_⟩::t => some t
  | a@⟨.word "const",_,true⟩::t => some (a::t)
  | _ => none

def handler (ts : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word "getCalls",.eq,.lb,.rb,.comma,.word "hasCalls",
    .eq,.lb,.rb,.semi,.word "const",.word "handler",.eq,.lc] ts
  let t ← trap "get" "getCalls" t
  let t ← trap "has" "hasCalls" (← take [.comma] t)
  endHandler (← take [.rc] t)

def start (name : String) : Parts :=
  [.word "const",.word name,.eq,.word "new",.word "Proxy",.lp]

def close : Parts := [.comma,.word "handler",.rp,.semi]

def item : Reader Term := fun t => do
  if let some u := take [.word "tier2"] t then return (.variable "tier2",u)
  ArrayFlatSpecies.Read.literal t

def task (mapped : Bool) : Reader Task := fun t => do
  let t ← take [.word "Array",.dot,.word "prototype",.dot,.word (ArrayFlat.textOf mapped),
    .dot,.word "call",.lp,.word "tier1",.comma] t
  if mapped then
    let t ← returned (← take [.word "function",.lp,.word "a",.rp,.lc] t)
    return (.identity,← take [.word "a",.semi,.rc,.rp,.semi] t)
  let (n,t) ← small t
  return (.flat n,← take [.rp,.semi] t)

def compare (name : String) : Reader Term := fun t => do
  let (xs,t) ← arrayTerm (← take (ArrayCopy.Read.compare ++ [.word name,.comma]) t)
  return (xs,← endAssertion t)

end Read

def parse (ts : Tokens) : Option Program := do
  let method := ArrayFlatSpecies.Read.preface ts
  let t ← Read.handler (method.getD ts)
  let (nested,t) ← arrayTerm (← take (Read.start "tier2") t)
  let t ← take (Read.close ++ Read.start "tier1" ++ [.lb]) t
  let (xs,t) ← ArrayFlat.Read.items Read.item .rb 12 t
  let (mode,t) ← Read.task method.isSome (← take Read.close t)
  let (gets,t) ← Read.compare "getCalls" t
  let (checks,[]) ← Read.compare "hasCalls" t | none
  return ⟨nested,.array xs,mode,gets,checks⟩

theorem separate (i : Nat) (t : Tokens) :
    Read.endHandler (⟨.word "const",i,false⟩::t) = none := rfl
end JsProof.Test262.ArrayFlatProxy
