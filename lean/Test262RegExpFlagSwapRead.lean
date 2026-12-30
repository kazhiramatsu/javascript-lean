import Test262RegExpFlagSwapRun

/-! A getter method containing an assignment to a null-returning
arrow. The affected key must be a built-in RegExp flag. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagSwap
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
open RegExpLiveCursor (simple safe)
abbrev lexAll := RegExpArrowScan.lexAll

def property : Reader Flag
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp ::
    .word "RegExp" :: .dot :: .word "prototype" :: .comma :: .text k ::
    .comma :: .lc :: .word "get" :: .lp :: .rp :: .lc :: ts => do
    let f ← RegExpFlags.order.find? (fun f => decide (f.key = .string k))
    let .word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "exec" ::
      .gt :: .lp :: .rp :: .word "=>" :: .word "null" :: .semi :: .rc ::
      .rc :: .rp :: .semi :: tail := ts | none
    return (f,tail)
  | _ => none

def variables : Reader (String × Text × String × Text)
  | .word "var" :: .word r :: .gt :: .word "RegExp" :: .lp :: .text p :: .comma ::
    .text fs :: .rp :: .semi :: .word "var" :: .word i :: .gt :: .text s :: .semi :: ts => do
    guard (simple p && fs == [103] && safe [] r && safe [r] i)
    return ((r,p,i,s),ts)
  | _ => none

def call (r i : String) : Reader (String × Text)
  | .word "var" :: .word d :: .gt :: .word base :: .lb :: .word "Symbol" :: .dot ::
    .word "replace" :: .rb :: .lp :: .word name :: .comma :: .text sub :: .rp ::
    .semi :: ts => do
    guard (safe [r,i] d && base == r && name == i)
    return ((d,sub),ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (f,ts) ← property (ts.map Lex.Token.kind)
  let ((r,p,i,s),ts) ← variables ts
  let ((d,sub),ts) ← call r i ts
  let (expected,[]) ← RegExpReplaceCompile.same d ts | none
  return ⟨f,r,i,d,p,s,sub,expected⟩

end JsProof.Test262.RegExpFlagSwap
