import Test262RegExpSplitIsRegExpRun

/-! Two fresh bindings and a single accessor method. Both the
mutation and the final observation refer to the same global. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitIsRegExp
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpFlagSwap (descriptor hooks)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
abbrev lexAll := RegExpArrowScan.lexAll

def boolean : String → Option Bool
  | "true" => some true
  | "false" => some false
  | _ => none

def setupSyntax : Reader (String × String × Bool × Source)
  | .word "var" :: .word n :: .gt :: .word b :: .semi ::
    .word "var" :: .word r :: .gt :: .word raw :: .semi :: ts => do
    guard (safe [] n && safe [n] r)
    let q ← RegExpModifier.spelling raw
    guard (simple q.pattern && (q.code == [] || q.code == [103]))
    return ((n,r,← boolean b,⟨q.pattern,q.code == [103],false⟩),ts)
  | _ => none

def method (n r : String) : Reader Bool
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word target :: .comma ::
    .word "Symbol" :: .dot :: .word "match" :: .comma :: .lc :: .word "get" :: .lp ::
    .rp :: .lc :: .word dst :: .gt :: .word b :: .semi :: .rc :: .rc :: .rp :: .semi :: ts => do
    guard (n = dst ∧ r = target)
    return (← boolean b,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((n,r,start,src),ts) ← setupSyntax (ts.map Lex.Token.kind)
  let (write,ts) ← method n r ts
  let .word recv :: .lb :: .word "Symbol" :: .dot :: .word "split" :: .rb :: .lp ::
    .text s :: .rp :: .semi :: ts := ts | none
  let [.word "assert",.dot,.word "sameValue",.lp,.word observed,
    .comma,.word expected,.rp,.semi] := ts | none
  guard (recv = r ∧ n = observed)
  return ⟨n,r,src,start,write,s,← boolean expected⟩

end JsProof.Test262.RegExpSplitIsRegExp
