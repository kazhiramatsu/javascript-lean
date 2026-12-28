import Test262RegExpTextReplaceRun
import Test262RegExpTextReader

/-! Accept a string or a pure two-argument arrow. Both substitutions
may independently select either argument. Free names are rejected. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTextReplace
open RegExpBorrowedText (Header)
open RegExpBorrowedText.Parser
open RegExpTextScan (Tokens Reader)
open RegExpTextArrow (Arrow)

def replacement (f : Header) : Reader Argument
  | .basic (.text s) :: xs => some (.text s,xs)
  | .basic .lp :: .basic (.word p) :: .basic .comma :: .basic (.word q) :: .basic .rp ::
      .basic (.word "=>") :: .template t :: xs => do
    let a : Arrow := ⟨p,q,t⟩
    guard (clean (p :: q :: f.names) && a.visible t.first && a.visible t.second)
    return (.arrow a,xs)
  | _ => none

def row (f : Header) : Reader Row := fun ts => do
  let (r,.basic .comma :: xs) ← args f (← assertion "sameValue" ts) | none
  let (a,.basic .rp :: .basic .comma :: .basic (.text s) :: tail) ← replacement f xs | none
  return (⟨r,a,s⟩,← close tail)

abbrev lexAll := RegExpTextScan.lexAll
def parse : Tokens → Option Program := scriptOf (header "replace" true) row

end JsProof.Test262.RegExpTextReplace
