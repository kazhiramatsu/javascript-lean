import Test262RegExpSplitOvershootRun

/-! The reader enforces all five restricted returns, the argument
and both result aliases, and consumes an optional empty statement
after the borrowed call. Only a single computed species key is read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitOvershoot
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
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpSplitRealm (initial loan)
open StringMatchIterator (species ctor)
open RegExpExec (execKey)
open RegExpExecArguments (read Saw saw)
abbrev lexAll := RegExpArrowScan.lexAll

def outer : Reader String
  | .word "var" :: .word n :: .gt :: .lc :: .word "get" :: .word "constructor" ::
    .lp :: .rp :: .lc :: .word "return" :: .lc :: .word "get" :: .lb :: .word "Symbol" ::
    .dot :: .word "species" :: .rb :: .lp :: .rp :: .lc :: .word "return" ::
    .word "function" :: .lp :: .rp :: .lc :: .word "return" :: .lc :: ts => do
    guard (safe [] n)
    return (n,ts)
  | _ => none

def methods (n : String) : Reader (Nat × String)
  | .word "get" :: .word "lastIndex" :: .lp :: .rp :: .lc :: .word "return" ::
    .decimal k :: .semi :: .rc :: .comma :: .word "set" :: .word "lastIndex" ::
    .lp :: .word arg :: .rp :: .lc :: .rc :: .comma :: .word "exec" ::
    .lp :: .rp :: .lc :: .word "return" :: .lb :: .rb :: .semi :: .rc :: ts => do
    guard (safe [n] arg && k ≤ 9007199254740991)
    return ((k,arg),ts)
  | _ => none

def call (n arg : String) : Reader (String × Text)
  | .rc :: .semi :: .rc :: .semi :: .rc :: .rc :: .semi :: .rc :: .rc :: .semi ::
    .word "var" :: .word d :: .gt :: .word "RegExp" :: .dot :: .word "prototype" ::
    .lb :: .word "Symbol" :: .dot :: .word "split" :: .rb :: .dot :: .word "call" ::
    .lp :: .word recv :: .comma :: .text s :: .rp :: .semi :: ts => do
    guard (safe [n,arg] d && recv == n)
    match ts with
    | .semi :: tail => return ((d,s),tail)
    | _ => return ((d,s),ts)
  | _ => none

def length (d : String) : Reader Nat
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word v :: .dot :: .word "length" ::
    .comma :: .decimal n :: .rp :: .semi :: ts => do
    guard (v = d ∧ n ≤ 9007199254740991)
    return (n,ts)
  | _ => none

def element (d : String) (k : Nat) : Reader Text
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word v :: .lb :: .decimal n ::
    .rb :: .comma :: .text s :: .rp :: .semi :: ts => do
    guard (v = d ∧ n = k)
    return (s,ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (n,ts) ← outer (ts.map Lex.Token.kind)
  let ((k,arg),ts) ← methods n ts
  let ((d,s),ts) ← call n arg ts
  let (count,ts) ← length d ts
  let (a,ts) ← element d 0 ts
  let (b,[]) ← element d 1 ts | none
  return ⟨n,d,k,s,count,a,b⟩

end JsProof.Test262.RegExpSplitOvershoot
