import Test262TypedCtorObjectSyntax

/-!
The sparse object has a property beyond its stated length. The
extra Symbol must not be converted. The conditional explicitly
tests both missing/NaN cells in both the floating and integer arms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObject
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take text word datum)
open TypedFromEdit (nat)
open Assignments (ascii)

def small (n : Nat) := Datum.number (.ofNat n)

namespace Read

def cut (t : Tokens) : Option Program := do
  let t ← head false "TypedArray" t
  let (x,t) ← nat (← take [.word "let",.word "values",.eq,.lb] t)
  let ((k,y),t) ← TypedFromTruncate.Read.method (← take [.comma] t)
  guard (k = 0)
  let (z,t) ← nat (← take [.comma] t)
  let t ← construct "ta" "TypedArray" "values" (← take [.rb,.semi] t)
  let t ← TypedFromTruncate.Read.check t
  let (n,t) ← nat (← take [.dot,.word "length",.comma] t)
  let (a,t) ← TypedFromTruncate.Read.observe 0 (← close t)
  let (b,t) ← TypedFromTruncate.Read.observe 1 t
  let (c,t) ← TypedFromTruncate.Read.observe 2 t
  let [] ← ending t | none
  return ⟨.cut ⟨x,k,y,z,n,a,b,c⟩,n,[small a,small b,small c]⟩

def branch (x : Datum) (t : Tokens) : Option Tokens := do
  let (a,t) ← observe 1 (← take [.lc] t)
  let (b,t) ← observe 4 t
  guard (a = x ∧ b = x)
  take [.rc] t

def sparseData : Reader (Nat × Text) := fun t => do
  let t ← take [.word "var",.word "obj",.eq,.lc,.str (ascii "0"),.colon,
    .word "null",.comma,.str (ascii "2"),.colon] t
  let (x,t) ← nat t
  let (s,t) ← text (← take [.comma,.str (ascii "3"),.colon] t)
  guard (s = ascii "7")
  let t ← take [.comma,.str (ascii "4"),.colon,.word "NaN",.comma,
    .str (ascii "5"),.colon,.word "Symbol",.lp,.str (ascii "1"),.rp,
    .comma,.word "length",.colon,.decimal 5,.rc,.semi] t
  return ((x,s),t)

def sparse (t : Tokens) : Option Program := do
  let ((x,s),t) ← sparseData t
  let t ← construct "typedArray" "TA" "obj" (← head false "TA" t)
  let (n,t) ← size t
  let (a,t) ← observe 0 t
  let (b,t) ← observe 2 t
  let (c,t) ← observe 3 t
  let (v,t) ← observe 5 t
  guard (v = .undef)
  let t ← identity t
  let t ← take [.word "if",.lp,.word "isFloatTypedArrayConstructor",.lp,.word "TA",.rp,.rp] t
  let t ← branch (.number .nan) t
  let t ← branch (small 0) (← take [.word "else"] t)
  let [] ← ending t | none
  return ⟨.sparse x s,n,[a,small 0,b,c,small 0]⟩
end Read

def parse (ts : Tokens) : Option Program :=
  Read.cut ts <|> Read.gen true ts <|> Read.gen false ts <|> Read.like ts <|> Read.sparse ts
end JsProof.Test262.TypedCtorObject
