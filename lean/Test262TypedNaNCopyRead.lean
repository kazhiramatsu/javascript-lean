import Test262TypedSetPayload

/-!
Keep the argument-free native slice separate from the copyWithin
helper. Collect every numeric operand from the source. Require both
Uint8Array constructions, the exact comparison, and the complete
argument-factory selection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedNaNCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedCallback.Read (binding nat)
open TypedSetPayload.Read (ending inspect)
open KeyedTable.Read (take)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Program where
  | clone
  | duplicate (factor offset first : Nat)
  deriving Repr, Lean.ToExpr

namespace Read

def compare (a b : String) (t : Tokens) : Option Tokens :=
  take [.word "assert",.lp,.word "compareArray",.lp,.word a,.comma,.word b,.rp,.rp,.semi] t

def clone (t : Tokens) : Option Program := do
  let t ← take [.rp,.lc] t
  let t ← take [.word "new",.word "FloatArray",.lp,.word "NaNs",.rp,.semi]
    (← take (binding "subject") t)
  let t ← take [.word "var",.word "sliced",.comma,.word "subjectBytes",.comma,
    .word "slicedBytes",.semi] t
  let t ← take [.word "sliced",.eq,.word "subject",.dot,.word "slice",.lp,.rp,.semi] t
  let t ← take (inspect "subjectBytes" "subject") t
  let t ← take (inspect "slicedBytes" "sliced") t
  let t ← compare "subjectBytes" "slicedBytes" t
  let [] ← take [.rc,.comma,.word "floatArrayConstructors",.rp,.semi] t | none
  return .clone

def copy (t : Tokens) : Option Program := do
  let t ← take [.comma,.word "makeCtorArg",.rp,.lc] t
  let t ← take [.word "new",.word "FloatArray",.lp,.word "makeCtorArg",.lp,.word "NaNs",
    .dot,.word "length",.word "*"] (← take (binding "subject") t)
  let (factor,t) ← nat t
  let t ← take [.rp,.rp,.semi,.word "NaNs",.dot,.word "forEach",.lp,.word "function",
    .lp,.word "v",.comma,.word "i",.rp,.lc] t
  let t ← take [.word "subject",.lb,.word "i",.rb,.eq,.word "v",.semi,.rc,.rp,.semi] t
  let t ← take [.word "var",.word "originalBytes",.comma,.word "copiedBytes",.semi] t
  let t ← take [.word "NaNs",.dot,.word "length",.word "*",.word "FloatArray",.dot,
    .word "BYTES_PER_ELEMENT",.semi] (← take (binding "length") t)
  let t ← take [.word "originalBytes",.eq,.word "new",.word "Uint8Array",.lp,
    .word "subject",.dot,.word "buffer",.comma] t
  let (offset,t) ← nat t
  let t ← take [.comma,.word "length",.rp,.semi,.word "subject",.dot,.word "copyWithin",
    .lp,.word "NaNs",.dot,.word "length",.comma] t
  let (first,t) ← nat t
  let t ← take [.rp,.semi,.word "copiedBytes",.eq,.word "new",.word "Uint8Array",.lp,
    .word "subject",.dot,.word "buffer",.comma,.word "length",.rp,.semi] t
  let [] ← take ending (← compare "originalBytes" "copiedBytes" t) | none
  return .duplicate factor offset first

end Read

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function",.word "body",
    .lp,.word "FloatArray"] t
  Read.clone t <|> Read.copy t
end JsProof.Test262.TypedNaNCopy
