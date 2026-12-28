import Test262IteratorLocateSearch
import ObjectToPrimitive

/-!
Generic array searches on a fixed or length-tracking typed array.
A single argument object may resize the buffer during ToIntegerOrInfinity.
Every write and both search calls must use the same receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open ArraySearch (Method Request Query Searches Visits Trail)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorLocate.lexAll

structure Edit where
  size : Nat
  value : Number
  deriving Repr, Lean.ToExpr

structure Assertion where
  method : Method
  needle : Option Nat
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Case where
  size : Nat
  fixed : Bool
  write : Write
  change : Edit
  first : Assertion
  fromIndex : Option Number
  last : Assertion
  deriving Repr, Lean.ToExpr

def view (fixed : Bool) (n : Nat) : Region := ⟨0,if fixed then some n else none⟩

def Case.buffer (c : Case) := Mutation.apply (IteratorStable.empty c.size) (.fill c.write)
def Case.region (c : Case) := view c.fixed c.size

namespace Read

def bytesFor (family : String) : Reader Nat := fun t => do
  let t ← take [.word "for",.lp,.word "let",.word "ctor",.word "of",.word family,.rp,.lc,
    .word "const",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp] t
  let (n,t) ← width t
  let (max,t) ← width (← take [.comma] t)
  guard (max = 8)
  return (n,← take [.rp,.semi] t)

def array (n : Nat) : Reader (Name × Bool) := fun t => do
  let (x,t) ← name (← take [.word "const"] t)
  let t ← take [.eq,.word "new",.word "ctor",.lp,.word "rab"] t
  match x with
  | .tracking => return ((x,false),← take [.rp,.semi] t)
  | .fixed => return ((x,true),← take [.comma,.decimal 0,.comma,.decimal n,.rp,.semi] t)
  | _ => none

def use (x : Name) : List KeyedTable.Read.Atom := [.word "MayNeedBigInt",.lp,.word x.text,.comma]

def write (x : Name) : Reader Write := fun t => do
  if let some t := take [.word x.text,.lb] t then
    let (i,t) ← nat t
    let (n,t) ← nat (← take ([.rb,.eq] ++ use x) t)
    return (⟨i,some 1,.constant n⟩,← take [.rp,.semi] t)
  if let some t := take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi,.word "i",
      .word "<"] t then
    let (k,t) ← nat t
    let (r,t) ← IteratorStable.Read.rule (← take ([.semi,.word "++",.word "i",.rp,.lc,.word x.text,
      .lb,.word "i",.rb,.eq] ++ use x) t)
    return (⟨0,some k,r⟩,← take [.rp,.semi,.rc] t)
  return (⟨0,some 0,.linear⟩,t)

def change : Reader Edit := fun t => do
  let ⟨.word "=>",_,false⟩::t ← take [.word "let",.word "evil",.eq,.lc,
    .word "valueOf",.colon,.lp,.rp] t | none
  let (n,t) ← width (← take [.lc,.word "rab",.dot,.word "resize",.lp] t)
  let ⟨.word "return",_,_⟩::arg::t ← take [.rp,.semi] t | none
  guard (!arg.line)
  let (v,t) ← number (arg::t)
  return (⟨n,v⟩,← take [.semi,.rc,.rc,.semi] t)

end Read
end JsProof.Test262.IteratorSearch
