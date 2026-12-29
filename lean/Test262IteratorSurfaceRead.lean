import Test262IteratorSurfaceTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorSurface
open BoundInvocation (Input)
open PrototypeGuards (consume bool lines)
open PrototypeGlobals (finish)
open JsProof.Test262.Runtime (Tokens)

abbrev lexAll := BoundInvocation.lexAll

def rejectCall (err : String) (ts : Input) : Option Program := do
  guard (err == "TypeError" || err == "RangeError")
  let tail ← consume [.comma,.lp,.rp,.arrow] ts
  let (isNew,rest) := match tail with
    | .word "new" :: t => (true,t)
    | _ => (false,tail)
  let [] ← finish (← consume [.word "Iterator",.lp,.rp] rest) | none
  return .throws isNew (err == "TypeError")

def extend (x : String) (ts : Input) : Option Program := do
  guard (BoundInvocation.identifier x)
  let t ← consume [.word "extends",.word "Iterator",.lc,.rc] ts
  let .word b :: tail ← consume [.word "new",.word x,.lp,.rp,.word "instanceof",
    .word "Iterator",.comma] (← assertion t) | none
  let [] ← finish tail | none
  return .subclass (← bool b)

def decode : Input → Option Program
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: ts =>
    rejectCall err ts
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts =>
    match ts with
    | .word "typeof" :: .word "Iterator" :: .comma :: .str s :: tail => do
      let [] ← finish tail | none
      return .typeof s
    | _ => preceding ts
  | .word "class" :: .word x :: ts => extend x ts
  | ts => reflect .none ts

def parse (ts : Tokens) : Option Program := do
  guard (lines ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    lines ts = true ∧ decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorSurface
