import Test262RegExpLiteralRenderingRun
import Test262RegExpLiteralRenderingScan

/-! A nonempty sequence of literal comparisons or direct assertions.
The only eval accepts a single delimited literal as its entire text.
The original text is retained for the independent evaluation check. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpLiteralRendering
open RegExpTextScan (Tokens Reader)
open Values (Text)
abbrev lexAll := RegExpLiteralRenderingScan.lexAll

def guarded : Reader Row
  | .basic (.word "if") :: .basic .lp :: .literal s [] :: .basic .dot ::
    .basic (.word "source") :: .basic (.word "!==") :: .basic (.text x) :: .basic .rp ::
    .basic .lc :: .basic (.word "throw") :: .basic (.word "new") ::
    .basic (.word "Test262Error") :: .basic .lp :: .basic (.text m) :: .basic .rp ::
    .basic .semi :: .basic .rc :: ts => some (⟨none,s,x,.guarded m⟩,ts)
  | _ => none

def more : Nat → Tokens → Option (List Row)
  | _,[] => some []
  | n+1,ts => do
    let (r,xs) ← guarded ts
    return r :: (← more n xs)
  | _,_ => none

def argument : Text → Option Text
  | 47 :: rest => do
    let 47 :: rev := rest.reverse | none
    guard (!rev.isEmpty)
    return rev.reverse
  | _ => none

def assertions : Tokens → Option (List Row)
  | [] => some []
  | .basic (.word "assert") :: .basic .dot :: .basic (.word "sameValue") :: .basic .lp ::
    .literal s [] :: .basic .dot :: .basic (.word "source") :: .basic .comma ::
    .basic (.text x) :: .basic .rp :: .basic .semi :: ts => do
      return ⟨none,s,x,.assertion⟩ :: (← assertions ts)
  | _ => none

def parse : Tokens → Option Program
  | [.basic (.word "assert"),.basic .dot,.basic (.word "sameValue"),.basic .lp,
     .basic (.word "eval"),.basic .lp,.basic (.text t),.basic .rp,
     .basic .dot,.basic (.word "source"),.basic .comma,.basic (.text x),
     .basic .rp,.basic .semi] => do
       return ⟨⟨some t,← argument t,x,.assertion⟩,[]⟩
  | ts => do
    if let some (first :: rest) := assertions ts then return ⟨first,rest⟩
    let (first,xs) ← guarded ts
    return ⟨first,← more 9 xs⟩

end JsProof.Test262.RegExpLiteralRendering
