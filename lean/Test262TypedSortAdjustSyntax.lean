import Test262TypedSortResizeSyntax

/-!
Two source loops share the comparison factory and writer. Keep both
observations, including the assertion indices and the argument to
resize in each loop. Reject line terminators after return or before
the comparison arrow.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

inductive Check where
  | exactArray (data : Column)
  | members (count : Nat) (xs : Column) (i : Nat) (ys : Column) (j : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Row where
  count : Nat
  post : Check
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  fixed : Row
  tracking : Row
  deriving Repr, DecidableEq, Lean.ToExpr

def data (xs : List Nat) := xs.map (fun n => Datum.number (.ofNat n))
def source := [10,9,8,7]
def rising := [7,8,9,10]
def target : Bool → Region
  | false => ⟨0,some 4⟩
  | true => ⟨0,none⟩

namespace Read

def compareFn (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "ResizeAndCompare",.lp,.word "rab",.comma,
    .word "resizeTo",.rp,.lc,.word "return"] t
  let ⟨.lp,_,false⟩ :: t := t | none
  let t ← take [.word "a",.comma,.word "b",.rp] t
  let ⟨.word "=>",_,false⟩ :: t := t | none
  let t ← take [.lc,.word "rab",.dot,.word "resize",.lp,.word "resizeTo",.rp,.semi] t
  take [.rc] (← TypedSortResize.Read.afterOrdering t)

def writer (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.word "WriteUnsortedData",.lp,.word "taFull",.rp,.lc] t
  let t ← take [.word "for",.lp,.word "let",.word "i",.eq,.decimal 0,.semi] t
  let t ← take [.word "i",.word "<",.word "taFull",.dot,.word "length",.semi,
    .word "++",.word "i",.rp,.lc] t
  let t ← take [.word "taFull",.lb,.word "i",.rb,.eq,.word "MayNeedBigInt",.lp,
    .word "taFull",.comma,.decimal 10,.minus] t
  take [.word "i",.rp,.semi,.rc,.rc] t

def membership : Reader (Column × Nat) := fun t => do
  let (xs,t) ← IteratorResizeCallback.Read.items 9 (← take [.word "assert",.lp,.lb] t)
  let (i,t) ← nat (← take [.dot,.word "includes",.lp,.word "newData",.lb] t)
  return ((xs,i),← take [.rb,.rp,.rp,.semi] t)

def numbers := take [.word "ToNumbers",.lp,.word "taFull",.rp]

def check : Reader Check := fun t => do
  if let some t := IteratorResizeCallback.Read.compare t then
    let (xs,t) ← IteratorResizeCallback.Read.items 9 (← take [.comma,.lb] (← numbers t))
    return (.exactArray xs,← take [.rp,.semi] t)
  let t ← numbers (← take [.word "const",.word "newData",.eq] t)
  let t ← IteratorResizeCallback.Read.same (← take [.semi] t)
  let (n,t) ← nat (← take [.word "newData",.dot,.word "length",.comma] t)
  let ((xs,i),t) ← membership (← take [.rp,.semi] t)
  let ((ys,j),t) ← membership t
  return (.members n xs i ys j,t)

end Read
end JsProof.Test262.TypedSortAdjust
