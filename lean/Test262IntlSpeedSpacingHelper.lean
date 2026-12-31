import Test262IntlSpeedSpacingLex

/-!
Verify the complete makePart and addUnitParts bodies including return lines.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSpeedSpacing
open Values Objects


open IntlSpeed.Read (lit)
open PromiseMethod (take)
def make : Words := [.word "function",.word "makePart",.lp,.word "type",.comma,.word "value",
  .rp,.lc,.word "return"]
def makeTail : Words := [.word "#conditional",.lb,.lc,lit "type",.colon,.word "type",
  .comma,lit "value",.colon,.word "value",.rc,.rb,.colon,.lb,.rb,.semi,.rc]

def emit (kind : String) (v : Words) : Words :=
  (.word "makePart" :: .lp :: lit kind :: .comma :: v) ++ [.rp]

def addStart : Words :=
  [.word "function",.word "addUnitParts",.lp,.word "numberParts",.comma,
    .word "separators",.comma,.word "prefixText",.comma,.word "suffixText",.rp,.lc,.word "return"]

def addTail : Words :=
  [.rb,.dot,.word "concat",.lp] ++ emit "unit" [.word "prefixText"] ++ [.comma] ++
  emit "literal" [.word "separators",.dot,.word "prefix"] ++ [.comma,.word "numberParts",.comma] ++
  emit "literal" [.word "separators",.dot,.word "suffix"] ++ [.comma] ++
  emit "unit" [.word "suffixText"] ++ [.rp,.semi,.rc]

def helpers (ts : Tokens) : Option Tokens := do
  let ⟨.word "value",false⟩::t ← take (IntlSignParts.Read.helper ++ make) ts | none
  let ⟨.lb,false⟩::t ← take (makeTail ++ addStart) t | none
  take addTail t
end JsProof.Test262.IntlSpeedSpacing
