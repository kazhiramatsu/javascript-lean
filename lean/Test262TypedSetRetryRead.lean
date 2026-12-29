import Test262TypedSetCopyWorld
import Test262IteratorStableSyntax

/-!
The catch block changes the expected error class. Distinguish an
implicit TypeError from the test's sentinel error after normal return.
The helper has the passthrough selection as its third argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetRetry
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Visits)
open KeyedTable.Read (Reader take word text)
open Assignments (ascii)
open IteratorResize.Read (nat)
open TypedArrayStates (Layout target targetId bufferId)
open TypedSetGate (secondary)
open TypedSetGate.Id (typedSrc)
open TypedSetCopy (slots load)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open DataViews (Bytes zeros)
open Resizable (Block)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStable.lexAll

structure Program where
  family : Family
  count : Nat
  maximum : Nat
  after : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def implemented (base method description : String) (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "typeof",.word base] t
  let t ← take [.dot,.word "prototype",.dot,.word method,.comma,.str (ascii "function")] t
  take [.comma,.str (ascii description),.rp,.semi] t

def family : Reader Family := fun t => do
  let (name,t) ← word t
  let family ← match name with
    | "testWithBigIntTypedArrayConstructors" => some Family.big
    | "testWithTypedArrayConstructors" => some Family.numeric
    | _ => none
  return (family,← take [.lp] t)

def declare : Reader (Nat × Nat) := fun t => do
  let t ← take [.word "var",.word "BPE",.eq,.word "TA",.dot,.word "BYTES_PER_ELEMENT",.semi] t
  let t ← take [.word "var",.word "ab",.eq,.word "new",.word "ArrayBuffer",.lp] t
  let (n,t) ← nat (← take [.word "BPE",.word "*"] t)
  let (m,t) ← nat (← take [.comma,.lc,.word "maxByteLength",.colon,.word "BPE",.word "*"] t)
  return ((n,m),← take [.rc,.rp,.semi] t)

def attempt : Reader Nat := fun t => do
  let t ← take [.word "var",.word "expectedError",.semi,.word "try",.lc] t
  let (k,t) ← nat (← take [.word "ab",.dot,.word "resize",.lp,.word "BPE",.word "*"] t)
  let t ← take [.rp,.semi,.word "expectedError",.eq,.word "TypeError",.semi,.rc] t
  let t ← take [.word "catch",.lp,.word "_",.rp,.lc] t
  return (k,← take [.word "expectedError",.eq,.word "Test262Error",.semi,.rc] t)

def assertion (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "expectedError",.comma,.lp,.rp,.arrow,.lc] t
  let t ← take [.word "target",.dot,.word "set",.lp,.word "source",.comma,.decimal 0,.rp,.semi] t
  let t ← take [.word "throw",.word "new",.word "Test262Error",.lp] t
  take [.str (ascii "The `set` operation completed successfully."),.rp,.semi,.rc,.rp,.semi] t

def finish := take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi]

end Read

def parse (t : Tokens) : Option Program := do
  let t ← Read.implemented "TypedArray" "set" "implements TypedArray.prototype.set" t
  let t ← Read.implemented "ArrayBuffer" "resize" "implements ArrayBuffer.prototype.resize" t
  let (family,t) ← Read.family t
  let ((n,m),t) ← Read.declare (← take [.word "TA",.arrow,.lc] t)
  let t ← take [.word "var",.word "target",.eq,.word "new",.word "TA",.lp,.word "ab"] t
  let t ← take [.comma,.decimal 0,.comma,.decimal n,.rp,.semi] t
  let t ← take [.word "var",.word "source",.eq,.word "new",.word "TA",.lp,.word "new"] t
  let t ← take [.word "ArrayBuffer",.lp,.word "BPE",.word "*",.decimal n,.rp,.rp,.semi] t
  let (k,t) ← Read.attempt t
  let [] ← Read.finish (← Read.assertion t) | none
  return ⟨family,n,m,k⟩
end JsProof.Test262.TypedSetRetry
