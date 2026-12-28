import Test262RegExpFlagErrorTerms

/-! The expected constructor is resolved independently of the
throw site. No other statement before or after the invocation is
admitted in the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpFlagError
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open Objects.RegExpFlagError (Method)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def expected (ctor : String) : Reader Target
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: tail => do
    if name = ctor then return (.custom,tail)
    guard (name = "Test262Error")
    return (.harness,tail)
  | _ => none

def method : Reader Method
  | .lb :: .word "Symbol" :: .dot :: .word "match" :: .rb :: xs => some (.matchMethod,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "replace" :: .rb :: xs => some (.replaceMethod,xs)
  | _ => none

def call (rx : String) : Input → Reader (Method × Values.Datum)
  | .borrowed,.word "RegExp" :: .dot :: .word "prototype" :: xs => do
    let (op,.dot :: .word "call" :: .lp :: .word obj :: .rp :: tail) ← method xs | none
    guard (rx = obj)
    return ((op,.undef),tail)
  | .literal ..,.word obj :: xs => do
    guard (rx = obj)
    let (op,.lp :: .text s :: .rp :: tail) ← method xs | none
    return ((op,.text s),tail)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (name,xs) ← Parser.declaration (ts.map Lex.Token.kind)
  let ((rx,input),xs) ← Parser.setup name xs
  let (target,xs) ← Parser.expected name xs
  let ((op,arg),xs) ← Parser.call rx input xs
  let tail ← BigIntMethod.Parser.blockEnd xs
  let [] ← BigIntMethod.Parser.close none tail | none
  return ⟨input,op,arg,target⟩

end JsProof.Test262.RegExpFlagError
