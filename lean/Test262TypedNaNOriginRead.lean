import Test262TypedNaNCopyRead

/-!
Distinct readers for repeated construction and the postfix counter
callback. Require the helper binding and both byte views to refer to
the same source and result as the operations being checked.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedCallback.Read (binding nat)
open TypedSetPayload.Read (inspect)
open KeyedTable.Read (take)
open TypedNaNCopy.Read (compare)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Program where
  | twice
  | mapped (start : Nat)
  deriving Repr, Lean.ToExpr

namespace Read

def build (name : String) (t : Tokens) : Option Tokens := do
  take [.word "new",.word "FloatArray",.lp,.word "NaNs",.rp,.semi] (← take (binding name) t)

def done (a b : String) (t : Tokens) : Option Tokens := do
  take [.rc,.comma,.word "floatArrayConstructors",.rp,.semi] (← compare a b t)

def direct (t : Tokens) : Option Program := do
  let t ← build "second" (← build "first" t)
  let t ← take (inspect "firstBytes" "first") (← take [.word "var"] t)
  let t ← take (inspect "secondBytes" "second") (← take [.word "var"] t)
  let [] ← done "firstBytes" "secondBytes" t | none
  return .twice

def body (t : Tokens) : Option Tokens := do
  let t ← take [.word "function",.lp,.rp,.lc,.word "return"] t
  let ⟨.word "NaNs",_,false⟩::t := t | none
  let t ← KeyedScan.postfixInc (← take [.lb,.word "i"] t)
  take [.rb,.semi,.rc] t

def call (t : Tokens) : Option Program := do
  let t ← take [.word "var",.word "sampleBytes",.comma,.word "resultBytes",.semi]
    (← build "sample" t)
  let (i,t) ← nat (← take (binding "i") t)
  let t ← take [.word "sample",.dot,.word "map",.lp] (← take (binding "result") (← take [.semi] t))
  let t ← take [.rp,.semi] (← body t)
  let t ← take (inspect "sampleBytes" "sample") t
  let t ← take (inspect "resultBytes" "result") t
  let [] ← done "sampleBytes" "resultBytes" t | none
  return .mapped i

end Read

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function",.word "body",
    .lp,.word "FloatArray",.rp,.lc] t
  Read.direct t <|> Read.call t
end JsProof.Test262.TypedNaNOrigin
