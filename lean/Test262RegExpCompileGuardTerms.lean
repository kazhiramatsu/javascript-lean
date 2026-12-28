import Test262RegExpCompileGuardRun

/-! Closed failure probes. Each ordinary function thunk has an
empty parameter list and exactly one call, with no shadow declarations. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpCompileGuard.Parser
open RegExpRecompile (Expect)
open RegExpRecompile.Parser (legal literal)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)

def symbol (used : String) : Reader (Option String)
  | .word "var" :: .word name :: .gt :: .word "Symbol" :: .lp :: .text [] :: .rp ::
    .semi :: ts => do
    guard (legal name && decide (name ≠ used))
    return (some name,ts)
  | ts => some (none,ts)

def setup : Reader Site
  | .word "var" :: .word k :: .gt :: .word "RegExp" :: .dot :: .word "prototype" ::
    .dot :: .word "compile" :: .semi :: xs => do
    guard (legal k)
    let (opt,tail) ← symbol k xs
    return (.borrowed k opt,tail)
  | .word "var" :: .word k :: .gt :: .word pattern :: .semi :: xs => do
    guard (legal k)
    return (.bound k (← literal pattern),xs)
  | _ => none

def operand (localSymbol : Option String) : Reader Input
  | .lc :: .rc :: xs => some (.fresh .ordinary,xs)
  | .lb :: .rb :: xs => some (.fresh .array,xs)
  | .word "arguments" :: xs => some (.fresh .arguments,xs)
  | .word "undefined" :: xs => some (.primitive .undef,xs)
  | .word "null" :: xs => some (.primitive .null,xs)
  | .word "true" :: xs => some (.primitive (.flag true),xs)
  | .word "false" :: xs => some (.primitive (.flag false),xs)
  | .text s :: xs => some (.primitive (.text s),xs)
  | .decimal n :: xs => do
    guard (n ≤ 2^53)
    return (.primitive (.number (.ofNat n)),xs)
  | .word name :: xs => do
    guard (localSymbol = some name)
    return (.symbol name,xs)
  | _ => none

def invoke : Site → Reader Input
  | .borrowed k opt,.word name :: .dot :: .word "call" :: .lp :: xs => do
    guard (name = k)
    operand opt xs
  | .bound k _,.word name :: .dot :: .word "compile" :: .lp :: .word p :: .comma :: xs => do
    guard (name = k ∧ p = k)
    operand none xs
  | _,_ => none

def thrown (site : Site) : Reader Command
  | .word error :: .comma :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    let goal ← match error with
      | "TypeError" => some Expect.typeError
      | "SyntaxError" => some Expect.syntaxError
      | _ => none
    let (x,.rp :: tail) ← invoke site xs | none
    return (.throws goal x,← close none (← blockEnd tail))
  | _ => none

def typeExpr : Site → Tokens → Option Tokens
  | .borrowed k _,.word name :: ts => do guard (name = k); return ts
  | .bound ..,.word "RegExp" :: .dot :: .word "prototype" :: .dot :: .word "compile" :: ts =>
    some ts
  | _,_ => none

end JsProof.Test262.RegExpCompileGuard.Parser
