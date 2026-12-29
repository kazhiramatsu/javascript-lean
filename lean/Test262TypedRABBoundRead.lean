import Test262TypedRABCopySyntax

/-!
Read a resizable buffer declaration and the loop of constructor calls.
Offset and explicit length expressions remain separate. The conditional
block uses the actual BYTES_PER_ELEMENT and can omit the length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABBound
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take)
open IteratorResize.Read (nat)
open TypedRABCopy.Read (arrow)
abbrev Tokens := Lex.Tokens
def lexAll := IteratorSearch.lexAll

inductive Form where
  | literal (n : Nat)
  | minusWidth (n : Nat)
  | quotientPlus (n k : Nat)
  deriving Repr, Lean.ToExpr

structure Attempt where
  offset : Form
  count : Option Form
  deriving Repr, Lean.ToExpr

structure Program where
  size : Nat
  maximum : Nat
  all : List Attempt
  wider : Nat
  extra : List Attempt
  deriving Repr, Lean.ToExpr

namespace Read

def width := take [.word "ctor",.dot,.word "BYTES_PER_ELEMENT"]

def form : Reader Form := fun t => do
  let (n,t) ← nat t
  if let some t := take [.minus] t then return (.minusWidth n,← width t)
  if let some t := take [.word "/"] t then
    let (m,t) ← nat (← take [.plus] (← width t))
    return (.quotientPlus n m,t)
  return (.literal n,t)

def attempt : Reader Attempt := fun t => do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] t
  let t ← take [.lc,.word "new",.word "ctor",.lp,.word "rab",.comma] (← arrow t)
  let (offset,t) ← form t
  let (count,t) ← if let some t := take [.comma] t then do
      let (n,t) ← form t
      pure (some n,t)
    else some (none,t)
  return (⟨offset,count⟩,← take [.rp,.semi,.rc,.rp,.semi] t)

def attempts : Nat → Reader (List Attempt)
  | 0 => fun t => some ([],t)
  | n+1 => fun t => do
    if let some (c,t) := attempt t then
      let (cs,t) ← attempts n t
      return (c::cs,t)
    return ([],t)

end Read

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "const",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp] t
  let (n,t) ← nat t
  let (m,t) ← nat (← take [.comma] t)
  let t ← take [.rp,.semi,.word "for",.lp,.word "let",.word "ctor",.word "of",
    .word "ctors",.rp,.lc] t
  let (xs,t) ← Read.attempts 8 t
  let t ← Read.width (← take [.word "if",.lp] t)
  let (min,t) ← nat (← take [.word ">"] t)
  let (ys,t) ← Read.attempts 8 (← take [.rp,.lc] t)
  let [] ← take [.rc,.rc] t | none
  return ⟨n,m,xs,min,ys⟩
end JsProof.Test262.TypedRABBound
