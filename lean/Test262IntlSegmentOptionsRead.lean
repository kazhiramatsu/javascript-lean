import Test262IntlSegmentFieldsRead

/-!
Read both dense loops, the explicit trailing undefined slot, all three bound names, construction and the resolved options equality.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentOptions
open Values Objects


open IntlSegmentFields (Words q same)
open IntlDateFraction (take Reader)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := IntlSegmentFields.lexAll

structure Program where
  options : List Text
  fallback : Text
  deriving Lean.ToExpr,Repr

def values : Nat → Reader (List Text)
  | _,⟨.str s,_⟩::⟨.rb,_⟩::t => some ([s],t)
  | n+1,⟨.str s,_⟩::⟨.comma,_⟩::t => do
    let (ss,t) ← values n t
    return (s::ss,t)
  | _,_ => none

def push : Words := [.word "combinations",.dot,.word "push",.lp,.lb,.lc]
def done : Words := [.comma,.word "undefined",.comma,.rb,.rp,.semi]

def setup := [.semi,.word "const",.word "combinations",.eq,.lb,.rb,.semi] ++ push ++ [.rc,.comma]

def fill : Words := done ++ [.word "for",.lp,.word "const",.word "granularity",.word "of",
  .word "granularityOptions",.rp,.lc] ++ push ++
  [.word "granularity",.rc,.comma,.word "granularity"] ++ done ++ [.rc]

def iterate : Words := [.word "for",.lp,.word "const",.lb,.word "input",.comma,
  .word "granularity",.comma,.word "lineBreakStyle",.rb,.word "of",.word "combinations",.rp,
  .lc,.word "const",.word "segmenter",.eq,.word "new",.word "Intl",.dot,.word "Segmenter",.lp,
  .lb,.rb,.comma,.word "input",.rp,.semi,.word "const",.word "resolvedOptions",.eq,
  .word "segmenter",.dot,.word "resolvedOptions",.lp,.rp,.semi] ++
  same [.word "resolvedOptions",.dot,.word "granularity",.comma,.word "granularity"] ++ [.rc]

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "granularityOptions",.eq,.lb] ts
  let (gs,t) ← values 32 t
  let ⟨.str fallback,_⟩::t ← take setup t | none
  let [] ← take (fill ++ iterate) t | none
  return ⟨gs,fallback⟩

end JsProof.Test262.IntlSegmentOptions
