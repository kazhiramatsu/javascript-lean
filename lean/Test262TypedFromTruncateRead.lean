import Test262TypedFromEditRead

/-!
Read one dense literal with an object in the middle. A single
ordinary method sets the source length and returns a decimal number.
The parser requires the entire call and all four assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromTruncate
open KeyedTable.Read (take word Reader)
open TypedFromEdit (nat)

abbrev Tokens := Lex.Tokens
def lexAll := TypedFromEdit.lexAll

structure Program where
  left : Nat
  truncate : Nat
  middle : Nat
  right : Nat
  size : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def check := take [.word "assert",.dot,.word "sameValue",.lp,.word "ta"]

def observe (i : Nat) : Reader Nat := fun t => do
  let (x,t) ← nat (← take [.lb,.decimal i,.rb,.comma] (← check t))
  return (x,← take [.rp,.semi] t)

def method : Reader (Nat × Nat) := fun t => do
  let (k,t) ← nat (← take [.lc,.word "valueOf",.lp,.rp,.lc,.word "values",
    .dot,.word "length",.eq] t)
  let t ← take [.semi,.word "return"] t
  let ⟨_,_,false⟩ :: _ := t | none
  let (x,t) ← nat t
  return ((k,x),← take [.semi,.rc,.rc] t)

end Read

def parse (t : Tokens) : Option Program := do
  let (x,t) ← nat (← take [.word "let",.word "values",.eq,.lb] t)
  let ((cut,y),t) ← Read.method (← take [.comma] t)
  let (z,t) ← nat (← take [.comma] t)
  let t ← take [.rb,.semi,.word "let",.word "ta",.eq,.word "Int32Array",.dot,
    .word "from",.lp,.word "values",.rp,.semi] t
  let (n,t) ← nat (← take [.dot,.word "length",.comma] (← Read.check t))
  let (a,t) ← Read.observe 0 (← take [.rp,.semi] t)
  let (b,t) ← Read.observe 1 t
  let (c,[]) ← Read.observe 2 t | none
  return ⟨x,cut,y,z,n,a,b,c⟩
end JsProof.Test262.TypedFromTruncate
