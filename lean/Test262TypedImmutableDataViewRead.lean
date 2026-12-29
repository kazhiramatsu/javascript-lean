import Test262TypedImmutableDataViewWrite
import Test262BufferSlotsRead

/-!
Capture all three method spellings and check them against the shared DataView table. The two valueOf methods have no line break after return. Only optional literal assertion messages are ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)

open JsProof.Test262.Runtime (Lexeme Tokens)
open BufferSlots.Read (take ascii finish)

abbrev lex := BufferSlots.lex

structure Program where
  format : Format
  left : String
  right : String
  setter : String
  deriving Repr, DecidableEq, Lean.ToExpr

def approved (p : Program) :=
  decide (DataViewTable.lookup p.left = some ⟨false,p.format⟩) &&
  decide (DataViewTable.lookup p.right = some ⟨false,p.format⟩) &&
  decide (DataViewTable.lookup p.setter = some ⟨true,p.format⟩)

def hooks (s : String) (tag : String) (v : Lexeme) (ts : Tokens) : Option Tokens := do
  let ⟨t,false⟩ :: ts ← take [.word "var",.word s,.eq,.lc,.word "valueOf",.lp,.rp,.lc,
    .word "calls",.dot,.word "push",.lp,.str (ascii tag),.rp,.semi,.word "return"] ts | none
  guard (t = v)
  take [.semi,.rc,.rc,.semi] ts

def parse (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "iab",.eq,.lp,.word "new",.word "ArrayBuffer",.lp,
    .number 8,.rp,.rp,.dot,.word "transferToImmutable",.lp,.rp,.semi,
    .word "var",.word "view",.eq,.word "new",.word "DataView",.lp,.word "iab",.rp,.semi,
    .word "var",.word "calls",.eq,.lb,.rb,.semi] ts
  let ts ← hooks "byteOffset" offsetLabel (.number 0) ts
  let ts ← hooks "value" valueLabel (.str [49]) ts
  let ⟨.word a,_⟩ :: ts ← take [.word "assert",.dot,.word "sameValue",.lp,
    .word "view",.dot] ts | none
  let someOp ← DataViewTable.lookup a
  let ⟨.word b,_⟩ :: ts ← take [.lp,.word "byteOffset",.rp,.comma,.lp,
    .word "new",.word "DataView",.lp,.word "new",.word "ArrayBuffer",.lp,
    .number 8,.rp,.rp,.rp,.dot] ts | none
  let ts ← take [.lp,.word "byteOffset",.rp] ts
  let ts ← finish ts
  let ⟨.word c,_⟩ :: ts ← take [.word "calls",.eq,.lb,.rb,.semi,
    .word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,
    .word "function",.lp,.rp,.lc,.word "view",.dot] ts | none
  let ts ← take [.lp,.word "byteOffset",.comma,.word "value",.rp,.semi,.rc] ts
  let ts ← finish ts
  let ts ← take [.word "assert",.dot,.word "compareArray",.lp,.word "calls",.comma,
    .lb,.rb] ts
  let [] ← finish ts | none
  let p := Program.mk someOp.format a b c
  guard (approved p)
  pure p

end JsProof.Test262.TypedImmutableDataView
