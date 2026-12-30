import Test262RegExpFrozenRun
import Test262RegExpArrowScan

/-! A fresh stateful RegExp, three descriptor snapshots and two
expression arrows. The scanner checks the line before each arrow. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpFrozen
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpCursor (Context Method)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpStrictReset (safe)

abbrev lexAll := RegExpArrowScan.lexAll

def literal (r : String) : Option RegExpSyntax.Literal := do
  let '/' :: c :: '/' :: fs := bytes r | none
  guard ('a' ≤ c ∧ c ≤ 'z' ∨ 'A' ≤ c ∧ c ≤ 'Z' ∨ '0' ≤ c ∧ c ≤ '9')
  guard (fs = ['g'] ∨ fs = ['y'] ∨ fs = ['g','y'] ∨ fs = ['y','g'])
  RegExpSyntax.literal r

def binding : Reader (String × RegExpSyntax.Literal)
  | .word "var" :: .word r :: .gt :: .word rx :: .semi :: .word "Object" ::
    .dot :: .word "freeze" :: .lp :: .word id :: .rp :: .semi :: ts => do
    guard (safe [] r = true ∧ r = id)
    return ((r,← literal rx),ts)
  | _ => none

def observation (d : String) : Reader Probe
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word a :: .dot ::
    .word "writable" :: .comma :: .word b :: .rp :: .semi ::
    .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word c :: .dot ::
    .word "value" :: .comma :: .decimal v :: .rp :: .semi :: ts => do
    guard (d = a ∧ d = c ∧ (b = "true" ∨ b = "false") ∧ v ≤ 9007199254740991)
    return (⟨b == "true",v⟩,ts)
  | _ => none

def snapshot (r d : String) : Reader Probe
  | .word name :: .gt :: .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" ::
    .lp :: .word target :: .comma :: .text field :: .rp :: .semi :: ts => do
    guard (d = name ∧ target = r ∧ Key.string field = lastKey)
    observation d ts
  | _ => none

def invocation (r input op : String) : Reader Unit
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
    .lp :: .rp :: .word "=>" :: .word target :: .dot :: .word method :: .lp ::
    .word arg :: .rp :: .rp :: .semi :: ts => do
    guard (r = target ∧ op = method ∧ input = arg)
    return ((),ts)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let ((r,rx),.word "var" :: .word arg :: .gt :: .text s :: .semi :: .word "var" ::
    .word d :: rest) ← binding (ts.map Lex.Token.kind) | none
  guard (safe [r] arg && safe [r,arg] d)
  let (a,tail) ← snapshot r d (.word d :: rest)
  let (_,tail) ← invocation r arg "test" tail
  let (b,tail) ← snapshot r d tail
  let (_,tail) ← invocation r arg "exec" tail
  let (c,[]) ← snapshot r d tail | none
  return ⟨rx,s,a,b,c⟩

end JsProof.Test262.RegExpFrozen
