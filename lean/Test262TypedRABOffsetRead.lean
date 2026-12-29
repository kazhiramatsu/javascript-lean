import Test262IteratorResizeEditHelpers

/-!
A single Int8Array buffer shared by an auto-length and a fixed view.
Every resize and the repeated coercion use the same lexical bindings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take Reader)
open IteratorResize.Read (nat)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorResizeEdit.lexAll

structure Want where
  offset : Nat
  length : Nat
  deriving Lean.ToExpr

structure Program where
  capacity : Nat
  offset : Nat
  count : Nat
  begin : Nat
  tracked : Want
  fixed : Want
  deriving Lean.ToExpr

namespace Read

def result (label fromName : String) : Reader Want := fun t => do
  let t ← take [.word "rab",.dot,.word "resize",.lp,.decimal 0,.rp,.semi] t
  let t ← take [.word "let",.word label,.eq,.word fromName,.dot,.word "subarray",.lp,
    .word "start",.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word label,.dot,
    .word "byteOffset",.comma] t
  let (off,t) ← nat t
  let t ← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,.word label,.dot,
    .word "length",.comma] t
  let (count,t) ← nat t
  return (⟨off,count⟩,← take [.rp,.semi] t)

def setup : Reader (Nat × Nat × Nat) := fun t => do
  let t ← take [.word "let",.word "rab",.eq,.word "new",.word "ArrayBuffer",.lp] t
  let (size,t) ← nat t
  let t ← take [.comma,.lc,.word "maxByteLength",.colon,.decimal size,.rc,.rp,.semi] t
  let t ← take [.word "let",.word "autoLength",.eq,.word "new",.word "Int8Array",.lp,
    .word "rab",.comma] t
  let (off,t) ← nat t
  let t ← take [.rp,.semi,.word "let",.word "withLength",.eq,.word "new",.word "Int8Array",.lp] t
  let (count,t) ← nat (← take [.word "rab",.comma,.decimal off,.comma] t)
  return ((size,off,count),← take [.rp,.semi] t)

def edit (size : Nat) : Reader Nat := fun t => do
  let t ← take [.word "let",.word "start",.eq,.lc,.word "valueOf",.lp,.rp,.lc] t
  let t ← take [.word "rab",.dot,.word "resize",.lp,.decimal size,.rp,.semi,.word "return"] t
  let (n,t) ← nat t
  return (n,← take [.semi,.rc,.rc,.semi] t)

end Read

def parse (ts : Tokens) : Option Program := do
  let ((size,off,count),t) ← Read.setup ts
  let (n,t) ← Read.edit size t
  let (tracked,t) ← Read.result "resultAutoLength" "autoLength" t
  let (fixed,[]) ← Read.result "resultWithLength" "withLength" t | none
  return ⟨size,off,count,n,tracked,fixed⟩

end JsProof.Test262.TypedRABOffset
