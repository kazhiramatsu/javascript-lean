import Test262RegExpInvalidControlProbe

/-! Strict parser for the producer and consumer. The name of the
generator and the lexical bindings in the diagnostic templates
must agree with their declarations. All commands must be consumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpInvalidControl
abbrev lexAll := RegExpInvalidControlScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open Values (Text)

def loop (g : String) : Reader (Text × Text)
  | .word "for" :: .lp :: .word "let" :: .word "letter" :: .word "of" ::
      .word called :: .lp :: .rp :: .rp :: .lc :: .word "var" :: .word "source" ::
      .gt :: .text left :: .sign false :: .word "letter" :: tail => do
    guard (called = g)
    match tail with
    | .semi :: ts => return ((left,[]),ts)
    | .sign false :: .text right :: .semi :: ts => return ((left,right),ts)
    | _ => none
  | _ => none

def construct (g : String) : Reader String
  | .word "var" :: .word rx :: .gt :: .word "new" :: .word "RegExp" :: .lp ::
      .word "source" :: .rp :: .semi :: .word "if" :: .lp :: .word "letter" :: .dot ::
      .word "length" :: .word ">" :: .decimal 0 :: .rp :: .lc :: ts => do
    guard (names [g] rx)
    return (rx,ts)
  | _ => none

def code (g rx : String) : Reader String
  | .word "var" :: .word c :: .gt :: .word "letter" :: .dot :: .word "charCodeAt" ::
      .lp :: .decimal 0 :: .rp :: .semi :: ts => do
    guard (names [rx,g] c)
    return (c,ts)
  | _ => none

def remainder (g rx c : String) : Reader (String × Nat)
  | .word "var" :: .word s :: .gt :: .word "String" :: .dot :: .word "fromCharCode" ::
      .lp :: .word n :: .word "%" :: .decimal d :: .rp :: .semi :: ts => do
    guard (names [c,rx,g] s && n = c && 0 < d && d ≤ 65536)
    return ((s,d),ts)
  | _ => none

def read (ts : Tokens) : Option Program := do
  let (p,ts) ← producer ts
  let ((left,right),ts) ← loop p.name ts
  let (rx,ts) ← construct p.name ts
  let (c,ts) ← code p.name rx ts
  let ((s,d),ts) ← remainder p.name rx c ts
  let (first,inside,outside) ← readCommands p.name rx c s ts
  return ⟨p.before,p.filter,p.range,⟨left,right,d,first,inside,outside⟩⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  Parser.read (← Parser.kinds false false ts)

end JsProof.Test262.RegExpInvalidControl
