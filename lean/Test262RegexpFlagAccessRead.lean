import Test262RegexpFlagAccessInput

/-! An assertion is either a direct flag access, an extracted getter
call or a constructor inside an expected SyntaxError callback. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13500

namespace JsProof.Test262.RegexpFlagAccess
abbrev lexAll := StringFlagsScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)

def expected : Reader Values.Datum
  | .word "undefined" :: xs => some (.undef,xs)
  | xs => do
    let (b,tail) ← SymbolDescriptor.Parser.flag xs
    return (.flag b,tail)

def assertion (env : Option Binding) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    if let some b := env then
      let (x,.comma :: tail) ← borrowed b false xs | none
      let (d,rest) ← expected tail
      return (.borrowed b.f x (.normal (.primitive d)),← close none rest)
    let ((rx,f),.comma :: tail) ← direct xs | none
    let (yes,rest) ← SymbolDescriptor.Parser.flag tail
    return (.direct rx f yes,← close none rest)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word kind :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    if let some b := env then
      guard (kind = "TypeError")
      let (x,tail) ← borrowed b true xs
      return (.borrowed b.f x .typeError,← close none (← blockEnd tail))
    guard (kind = "SyntaxError")
    let (rx,tail) ← construct xs
    return (.rejected rx,← close none (← blockEnd tail))
  | _ => none

def all (env : Option Binding) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,xs => do
    let (s,tail) ← assertion env xs
    return s :: (← all env n tail)

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let (env,rest) ← Parser.header (ts.map (·.kind))
  guard (!rest.isEmpty)
  Parser.all env ts.length rest

end JsProof.Test262.RegexpFlagAccess
