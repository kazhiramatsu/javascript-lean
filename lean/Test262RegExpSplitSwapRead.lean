import Test262RegExpSplitSwapRun

/-! Restrict the expression to a literal separator, one own
valueOf method and a null-returning arrow without parameters. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitSwap
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)
open RegExpReplaceCompile (Receiver fnObject)
open RegExpActions (Prototype prototype prototype_read)
open RegExpExec (execKey)
open RegExpFlags (Flag)
open RegExpMatchReject (put written)
open RegExpTextSeparator (Source initial make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpExecArguments (read saw Saw)
open RegExpLiveCursor (simple safe)
abbrev lexAll := RegExpArrowScan.lexAll

def head : Reader (String × Source × String × Text)
  | .word "var" :: .word r :: .gt :: .word raw :: .semi ::
    .word "var" :: .word d :: .gt :: .word recv :: .lb :: .word "Symbol" ::
    .dot :: .word "split" :: .rb :: .lp :: .text s :: .comma :: ts => do
    let p ← RegExpModifier.spelling raw
    guard (simple p.pattern && (p.code == [] || p.code == [103]))
    guard (safe [] r && safe [r] d && recv == r)
    return ((r,⟨p.pattern,p.code == [103],false⟩,d,s),ts)
  | _ => none

def body : Reader Nat
  | .lc :: .word "valueOf" :: .lp :: .rp :: .lc :: .word "RegExp" ::
    .dot :: .word "prototype" :: .dot :: .word "exec" :: .gt :: .lp ::
    .rp :: .word "=>" :: .word "null" :: .semi :: .word "return" :: .decimal n ::
    .semi :: .rc :: .rc :: .rp :: .semi :: ts => do
    guard (n ≤ 9007199254740991)
    return (n,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((r,p,d,s),ts) ← head (ts.map Lex.Token.kind)
  let (limit,[.word "assert",.dot,.word "sameValue",.lp,.word n,.dot,.word "length",
    .comma,.decimal k,.rp,.semi]) ← body ts | none
  guard (n = d ∧ k ≤ 9007199254740991)
  return ⟨r,d,p,s,limit,k⟩

end JsProof.Test262.RegExpSplitSwap
