import Test262TypedRABProbeBranch

/-!
A bounded constructor loop with an arbitrary list of negative search
positions and numeric results. The assertion message concatenates
a string and the same numeric position, both primitive and total.
Repeated grow/fill/shrink cycles keep the original receiver and buffer.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBackward
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness SetRead)
open DataViews (Bytes zeros)
open TypedArrayResize (format)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (State Memory emitted concrete atIndex)
open IteratorSearch (Edit start update argument)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open IteratorResize.Read (nat)
open TypedArrays.Search (Input Backing Invoked Matched)
open TypedArrayFamily (Family)
open ForOf.Resize (scalar conversion load)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

structure Row where
  negative : Nat
  expected : Number
  deriving Repr, Lean.ToExpr

def Row.position (r : Row) := (Number.ofNat r.negative).negate

structure Program where
  size : Nat
  value : Nat
  next : Nat
  rows : List Row
  deriving Repr, Lean.ToExpr

def Program.storage (p : Program) : Buffer := ⟨p.next,fun _ => p.value⟩
def Program.needle (p : Program) : V := .primitive (.number (.ofNat p.value))
def Program.edit (p : Program) (r : Row) : Edit := ⟨p.next,r.position⟩
def view : Region := ⟨0,none⟩

namespace Read

def width : List KeyedTable.Read.Atom := [.word "*",.word "TA",.dot,.word "BYTES_PER_ELEMENT"]

def rows : Nat → List Row → Reader (List Row)
  | 0,_,_ => none
  | n+1,acc,t => do
    if let some rest := take [.rb,.semi] t then return (acc.reverse,rest)
    let (k,t) ← nat (← take [.lb,.minus] t)
    guard (0 < k)
    let (v,t) ← number (← take [.comma] t)
    let rest ← take [.rb] t
    if let some tail := take [.comma] rest then return ← rows n (⟨k,v⟩::acc) tail
    return ((⟨k,v⟩::acc).reverse,← take [.rb,.semi] rest)
end Read

def parse (t : Tokens) : Option Program := do
  let (n,t) ← nat (← take [.word "testWithTypedArrayConstructors",.lp,.word "function",.lp,
    .word "TA",.rp,.lc,.word "var",.word "byteLength",.eq] t)
  let (rs,t) ← Read.rows 32 [] (← take (Read.width ++ [.semi,.word "var",.word "rab",.eq,
    .word "new",.word "ArrayBuffer",.lp,.decimal 0,.comma,.lc,.word "maxByteLength",.colon,
    .word "byteLength",.rc,.rp,.semi,.word "var",.word "ta",.eq,.word "new",.word "TA",.lp,
    .word "rab",.rp,.semi,.word "var",.word "indices",.eq,.lb]) t)
  let (v,t) ← nat (← take [.word "for",.lp,.word "var",.word "i",.eq,.decimal 0,.semi,
    .word "i",.word "<",.word "indices",.dot,.word "length",.semi,.word "++",.word "i",.rp,.lc,
    .word "var",.word "index",.eq,.word "indices",.lb,.word "i",.rb,.lb,.decimal 0,.rb,.semi,
    .word "var",.word "expected",.eq,.word "indices",.lb,.word "i",.rb,.lb,.decimal 1,.rb,.semi,
    .word "var",.word "searchElement",.eq] t)
  let (k,t) ← nat (← take [.semi,.word "rab",.dot,.word "resize",.lp,.word "byteLength",.rp,
    .semi,.word "ta",.dot,.word "fill",.lp,.word "searchElement",.rp,.semi,.word "var",
    .word "indexValue",.eq,.lc,.word "valueOf",.lp,.rp,.lc,.word "rab",.dot,.word "resize",.lp] t)
  let ⟨.word "index",_,false⟩::t ← take (Read.width ++ [.rp,.semi,.word "return"]) t | none
  let [] ← take [.semi,.rc,.rc,.semi,.word "assert",.dot,.word "sameValue",.lp,.word "ta",
    .dot,.word "lastIndexOf",.lp,.word "searchElement",.comma,.word "indexValue",.rp,
    .comma,.word "expected",.comma,.str (Assignments.ascii "For index "),.plus,.word "index",
    .rp,.semi,.rc,.rc,.comma,.word "null",.comma,.lb,.str (Assignments.ascii "passthrough"),
    .rb,.rp,.semi] t | none
  return ⟨n,v,k,rs⟩
end JsProof.Test262.TypedRABBackward
