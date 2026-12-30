import Test262RegExpFlagHookRun

/-! One closed for-of Script with an explicit test inside valueOf,
a pre-call assertion and a final includes query. The supported
replacement call has a missing second argument and an empty subject. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpFlagHook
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
open RegExpLiveCursor (Names Placed place placed result construct Constructed constructed)
open RegExpExecArguments (read saw Saw)
open RegExpMatchReject (put written)
open RegExpLiveCursor (inner safe simple constructExpr assertion)
open RegExpCompileCommit (value)

abbrev lexAll := RegExpArrowScan.lexAll

def flagList : Nat → Reader (List Text)
  | _, .text f :: .rb :: .rp :: .lc :: ts => do
    guard (inner f)
    return ([f],ts)
  | n+1, .text f :: .comma :: ts => do
    guard (inner f)
    let (fs,tail) ← flagList n ts
    return (f::fs,tail)
  | _,_ => none

def head (r : String) : Reader Unit
  | .word recv :: .dot :: .word "lastIndex" :: .gt :: .lc :: .word "valueOf" :: .lp ::
    .rp :: .lc :: tail => do
    guard (r = recv)
    return ((),tail)
  | _ => none

def same (name : String) (ts : Tokens) : Option (Bool × Tokens) := do
  let ((),.comma :: .word b :: .rp :: .semi :: tail) ← assertion name ts | none
  return (← value b,tail)

def hook (n : Names) (ts : Tokens) : Option (Body × Tokens) := do
  let ((),tail) ← head n.receiver ts
  let (b,.word counter :: .gt :: .word bit :: .semi :: .word "return" :: .decimal k ::
    .semi :: .rc :: .rc :: .semi :: rest) ← same n.result tail | none
  guard (counter = n.result ∧ k ≤ 9007199254740991)
  return (⟨b,← value bit,k⟩,rest)

def call (r : String) : Reader Text
  | .word target :: .lb :: .word "Symbol" :: .dot :: .word "replace" :: .rb ::
    .lp :: .text s :: .rp :: .semi :: ts => do
    guard (r = target ∧ s = [])
    return (s,ts)
  | _ => none

def finalArg (name : String) : Tokens → Option Text
  | [.word f,.dot,.word "includes",.lp,.text s,.rp,.rp,.semi,.rc] => do
    guard (f = name)
    return s
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let .word "for" :: .lp :: .word "var" :: .word flag :: .word "of" :: .lb :: tail :=
    ts.map Lex.Token.kind | none
  let (fs,tail) ← flagList 7 tail
  let ((r,s),.word f :: .rp :: .semi :: .word "var" :: .word c :: .gt :: .word bit ::
    .semi :: tail) ← constructExpr tail | none
  guard (safe [] flag && safe [flag] r && safe [flag,r] c && flag == f)
  let n : Names := ⟨flag,r,c⟩
  let (b,tail) ← hook n tail
  let (a,tail) ← same c tail
  let (t,tail) ← call r tail
  let ((),.comma :: tail) ← assertion c tail | none
  let (neg,rest) := match tail with | .bang :: rest => (true,rest) | _ => (false,tail)
  return ⟨n,fs,s,← value bit,b,a,t,← finalArg flag rest,neg⟩

end JsProof.Test262.RegExpFlagHook
