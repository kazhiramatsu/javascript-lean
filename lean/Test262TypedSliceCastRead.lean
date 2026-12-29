import Test262TypedSpeciesCountRead
import Test262TypedSetGateSyntax

/-!
An explicit constructor choice for an otherwise argument-free slice.
The same array literal supplies all per-factory source elements and
all comparisons. Check each selected constructor spelling and use the
intrinsic constructor identities in the ternary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCast
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory address)
open ByteConversions (Column atIndex)
open TypedSpecies (Input original sourceBuffer outputBuffer resultId customId)
open TypedArrayIndex (Prepared Snapshot)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open KeyedTable.Read (take)
open Assignments (ascii)
open TypedCallback.Read (binding family same)
open TypedSpecies.Read (box species endAll)

abbrev Tokens := Lex.Tokens
abbrev Program := Input
def lexAll := TypedSpecies.lexAll

def pivot : Family → Element
  | .big => .bigInt64
  | _ => .int8

def alternative : Family → Element
  | .big => .bigUint64
  | _ => .uint8

def other (family : Family) (k : Element) :=
  if address .constructor k = address .constructor (pivot family)
  then alternative family else pivot family

namespace Read

def choose (f : Family) (t : Tokens) : Option Tokens := do
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.word "arr",.rp,
    .rp,.semi] t
  let t ← take [.word "TA"] (← take (binding "other") t)
  let t ← TypedSpeciesCount.Read.strictEqual t
  take [.word (pivot f).name,.word "?",.word (alternative f).name,.colon,.word (pivot f).name,
    .semi] t

def assign (t : Tokens) : Option Tokens := do
  let t ← take [.eq,.word "other",.semi] (← take species (← take box t))
  take [.word "sample",.dot,.word "slice",.lp,.rp,.semi] (← take (binding "result") t)

def assertions (t : Tokens) : Option Tokens := do
  let t ← take [.word "assert",.lp,.word "compareArray",.lp,.word "result",.comma,
    .word "arr",.rp,.comma,.str (ascii "values are set"),.rp,.semi] t
  let t ← take [.word "assert",.dot,.word "notSameValue",.lp,.word "result",.dot,
    .word "buffer",.comma,.word "sample",.dot,.word "buffer",.comma,
    .str (ascii "creates a new buffer"),.rp,.semi] t
  take [.word "result",.dot,.word "constructor",.comma,.word "other",.comma,
    .str (ascii "used the custom ctor"),.rp,.semi] (← take same t)

end Read

def parse (t : Tokens) : Option Program := do
  let (xs,t) ← TypedSetGate.Read.literal 11 (← take [.lb] (← take (binding "arr") t))
  let (f,t) ← family (← take [.semi] t)
  let t ← Read.choose f (← take (binding "sample") t)
  let [] ← endAll (← Read.assertions (← Read.assign t)) | none
  return ⟨f,xs⟩
end JsProof.Test262.TypedSliceCast
