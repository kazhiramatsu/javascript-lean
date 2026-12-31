import Test262SmTypedViewCore
import Test262SmTypedOffsetRun
import Test262SmGeneratorSyntaxGoal

/-!
Capture the buffer count and view size separately. A one-byte displacement on larger elements and any other offset expression are outside this grammar. Exact multiplication checks are shared between element types of matching byte width.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedOffset
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)


open AsyncFromSync (numberToken)
open SmTypedAcross (fits fits_iff)

abbrev lex := SmGeneratorSyntax.lex
abbrev scheme := SmGeneratorSyntax.scheme
abbrev piece := SmGeneratorSyntax.piece

structure Program where
  slots : Nat
  count : Nat
  expected : Nat
  deriving Lean.ToExpr

def sortField := take [.word "Int32Array",.dot,.word "prototype",.dot,.word "sort"]
def widthField := take [.word "ctor",.dot,.word "BYTES_PER_ELEMENT"]

def parse (ts : Tokens) : Option Program := do
  let t ← sortField (← take [.word "var",.word "sortFunctions",.eq,.lb] ts)
  let t ← take [.rb,.semi,.word "var",.word "otherGlobal",.eq,.word "$262",.dot,
    .word "createRealm",.lp,.rp,.dot,.word "global",.semi,.word "sortFunctions",.dot,
    .word "push",.lp,.word "otherGlobal",.dot] t
  let t ← take [.rp,.semi,.word "for",.lp,.word "var",.word "ctor",.word "of",
    .word "anyTypedArrayConstructors",.rp,.lc,.word "var",.word "ab",.eq,
    .word "new",.word "ArrayBuffer",.lp] (← sortField t)
  let (slots,t) ← numberToken t
  let t ← widthField (← take [.star] t)
  let t ← widthField (← take [.rp,.semi,.word "var",.word "ta",.eq,.word "new",.word "ctor",
    .lp,.word "ab",.comma] t)
  let (n,t) ← numberToken (← take [.comma] t)
  let t ← take [.rp,.semi,.word "var",.word "testArray",.eq,.word "new",.word "ctor",
    .lp,.word "ab",.comma,.number 0,.comma,.number 1,.rp,.semi,
    .word "testArray",.lb,.number 0,.rb,.eq,.number 1,.semi] t
  let t ← take [.word "for",.lp,.word "var",.word "sortFn",.word "of",.word "sortFunctions",
    .rp,.lc,.word "sortFn",.dot,.word "call",.lp,.word "ta",.rp,.semi,
    .word "assert",.dot,.word "sameValue",.lp,.word "testArray",.lb,.number 0,.rb,.comma] t
  let (expected,t) ← numberToken t
  let [] ← take [.rp,.semi,.rc,.rc] t | none
  pure ⟨slots,n,expected⟩

end JsProof.Test262.SmTypedOffset
