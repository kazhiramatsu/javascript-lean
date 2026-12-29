import Test262TypedRABLengthGetter
import Test262TypedRABIteratorStart

/-!
A length-tracking Int8 view and an iterator kept across a source
sequence of next requests, literal resize calls and observations.
Value and done refer to a single saved result, in the source order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABExhausted
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open Resizable (Block Resize resized)
open DataViews (zeros)
open IteratorResize (Region owner iterator layout heap request)
open IteratorIndexed (Level)
open TypedRABLength (Shape)
open KeyedTable.Read (take word datum Reader)
open IteratorResize.Read (nat)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorResize.lexAll

structure Pair where
  count : Nat
  offset : Nat
  deriving Repr, Lean.ToExpr

inductive Command where
  | resize (n : Nat)
  | check (pair : Pair)
  | next (done : Bool) (value : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  start : Nat
  maximum : Nat
  offset : Nat
  initial : Pair
  contents : List Nat
  commands : List Command
  deriving Repr, Lean.ToExpr

def Program.region (p : Program) : Region := ⟨p.offset,none⟩
def Program.shape (p : Program) : TypedRABLength.Shape := ⟨p.offset,none⟩

namespace Read

def field (base name : String) : List KeyedTable.Read.Atom :=
  [.word "assert",.dot,.word "sameValue",.lp,.word base,.dot,.word name,.comma]

def pair : Reader Pair := fun t => do
  let (n,t) ← nat (← take (field "ta" "length") t)
  let (o,t) ← nat (← take ([.rp,.semi] ++ field "ta" "byteOffset") t)
  return (⟨n,o⟩,← take [.rp,.semi] t)

def contents : Nat → Nat → List Nat → Reader (List Nat)
  | 0,_,_,_ => none
  | fuel+1,i,rev,t => do
    if let some t := take [.word "let",.word "it",.eq,.word "ta",.dot,.word "values",
        .lp,.rp,.semi,.word "let",.word "r",.semi] t then return (rev.reverse,t)
    let (v,t) ← nat (← take [.word "ta",.lb,.decimal i,.rb,.eq] t)
    contents fuel (i+1) (v::rev) (← take [.semi] t)

def command : Reader Command := fun t => do
  if let some (p,t) := pair t then return (.check p,t)
  if let some t := take [.word "rab",.dot,.word "resize",.lp] t then
    let (n,t) ← nat t
    return (.resize n,← take [.rp,.semi] t)
  let t ← take [.word "r",.eq,.word "it",.dot,.word "next",.lp,.rp,.semi] t
  let (.flag last,t) ← datum (← take (field "r" "done") t) | none
  let (v,t) ← datum (← take ([.rp,.semi] ++ field "r" "value") t)
  return (.next last v,← take [.rp,.semi] t)

def commands : Nat → List Command → Tokens → Option (List Command)
  | _,rev,[] => some rev.reverse
  | 0,_,_ => none
  | fuel+1,rev,t => do
    let (op,t) ← command t
    commands fuel (op::rev) t

def offset (t : Tokens) : Option (Nat × Tokens) := do
  if let some t := take [.comma] t then return ← nat t
  return (0,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (n,t) ← nat (← take [.word "let",.word "rab",.eq,.word "new",.word "ArrayBuffer",
    .lp] t)
  let (m,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon] t)
  let t ← take [.rc,.rp,.semi,.word "let",.word "ta",.eq,.word "new",
    .word "Int8Array",.lp,.word "rab"] t
  let (o,t) ← Read.offset t
  let (first,t) ← Read.pair (← take [.rp,.semi] t)
  let (vs,t) ← Read.contents 11 0 [] t
  let ops ← Read.commands 32 [] t
  return ⟨n,m,o,first,vs,ops⟩
end JsProof.Test262.TypedRABExhausted
