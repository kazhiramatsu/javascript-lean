import Test262TypedRABBatchSyntax

/-!
Synchronous sort calls on pre-existing resizable views. The source
sets up a full tracking write view independently of the sort target.
The optional comparison must validate the complete ordering body.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

inductive Order where
  | standard
  | oddFirst
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Command where
  | resize (n : Nat)
  | seed
  | sort (x : Name) (how : Order) (caught : Bool)
  | check (xs : List Datum)
  deriving Repr, Lean.ToExpr

inductive Piece where
  | setup (s : Setup)
  | writer (twice : Bool)
  | comparison
  | step (a : Command)
  | close
  deriving Repr, Lean.ToExpr

structure Context where
  setup : Setup
  twice : Bool
  custom : Bool
  deriving Repr, Lean.ToExpr

structure Script where
  context : Context
  commands : List Command
  deriving Repr, Lean.ToExpr

namespace Read

def setup : Reader Setup := fun t => do
  let (s,t) ← TypedRABBatch.Read.setup t
  return (s,← take [.word "const",.word "taFull",.eq,.word "new",.word "ctor",
    .lp,.word "rab",.comma,.decimal 0,.rp,.semi] t)

def writer : Reader Piece := fun t => do
  let t ← take [.word "function",.word "WriteUnsortedData",.lp,.rp,.lc,.word "for",.lp,
    .word "let",.word "i",.eq,.decimal 0,.semi] t
  let t ← take [.word "i",.word "<",.word "taFull",.dot,.word "length",.semi,
    .word "++",.word "i",.rp,.lc] t
  let t ← take [.word "taFull",.lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp,
    .word "taFull",.comma,.decimal 10,.minus] t
  let doubled := take [.decimal 2,.word "*"] t
  return (.writer doubled.isSome,← take [.word "i",.rp,.semi,.rc,.rc] (doubled.getD t))

def numeric (x : String) := take [.word x,.eq,.word "Number",.lp,.word x,.rp,.semi]

def sign (negative : Bool) (t : Tokens) : Option Tokens := do
  let ⟨.word "return",_,_⟩ :: ⟨_,_,false⟩ :: _ := t | none
  let t ← take [.word "return"] t
  if negative then return ← take [.minus,.decimal 1,.semi,.rc] t
  take [.decimal 1,.semi,.rc] t

def parity (odd : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "if",.lp,.word "a",.word "%",.decimal 2,
    .word "==",.decimal (if odd then 1 else 0),.word "&&"] t
  sign odd (← take [.word "b",.word "%",.decimal 2,.word "==",
    .decimal (if odd then 0 else 1),.rp,.lc] t)

def relation (negative : Bool) (t : Tokens) : Option Tokens := do
  sign negative (← take [.word "if",.lp,.word "a",.word (if negative then "<" else ">"),
    .word "b",.rp,.lc] t)

def afterOrdering (t : Tokens) : Option Tokens := do
  let t ← relation false (← relation true t)
  let ⟨.word "return",_,_⟩ :: ⟨.decimal 0,_,false⟩ :: t := t | none
  take [.semi,.rc] t

def comparison (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "OddBeforeEvenComparison",.lp,.word "a",.comma,
    .word "b",.rp,.lc] t
  afterOrdering (← parity false (← parity true (← numeric "b" (← numeric "a" t))))

end Read
end JsProof.Test262.TypedSortResize
