import Test262StringLocaleLegacySteps
import Test262StringCallsRead

/-! Optional fresh bindings, ordinary transfers and guarded comparisons.
The diagnostic expression must itself parse. It is unreachable when
the guard is false. Bare numeric and signed bases need parentheses. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.StringLocaleLegacy
abbrev lexAll := StringLiteralScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringCalls (Input)
open StringScripts.Parser (Scope)
open StringLocale (direction)
open StringCaseLegacy (Statement Invocation Guard)
open StringCaseLegacy.Parser (receiver)
open BigIntMethod.Parser (blockEnd)

def transfer (env : Scope) : Reader Statement := fun ts => do
  let (dest,.dot :: .word toName :: .gt :: .word "String" :: .dot :: .word "prototype" ::
    .dot :: .word fromName :: .semi :: rest) ← StringCalls.Parser.target env ts | none
  guard (toName = fromName)
  return (.transfer dest (← direction fromName),rest)

def invocation (env : Scope) : Reader Invocation := fun ts => do
  let (r,.dot :: .word name :: .lp :: .rp :: tail) ← receiver env ts | none
  return (⟨r,← direction name⟩,tail)

def diagnostic (env : Scope) : Tokens → Option Tokens
  | .text _ :: .sign false :: xs => do
    if let some (_,.rp :: rest) := invocation env xs then return ← blockEnd rest
    let .lp :: tail := xs | none
    let (_,.rp :: .rp :: rest) ← invocation env tail | none
    blockEnd rest
  | .text _ :: .rp :: xs => blockEnd xs
  | _ => none

def compare (env : Scope) : Reader Guard := fun xs => do
  let (call,.equal true negate :: tail) ← invocation env xs | none
  let (rhs,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: message) ← StringCalls.Parser.input env tail | none
  return (⟨call,negate,rhs⟩,← diagnostic env message)

def statement (env : Scope) : Reader (Scope × Statement)
  | .word "var" :: .word name :: .gt :: xs => do
    guard (env.safe name)
    let (x,.semi :: tail) ← StringCalls.Parser.input env xs | none
    return ((env.bind name false,.bind name x),tail)
  | .word "if" :: .lp :: xs => do
    let (g,tail) ← compare env xs
    return ((env,.verify g),tail)
  | ts => do
    let (s,tail) ← transfer env ts
    return ((env,s),tail)

def statements : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,.semi :: xs => statements n env xs
  | n+1,env,xs => do
    let ((next,s),tail) ← statement env xs
    return s :: (← statements n next tail)

end Parser

def parse (ts : Lex.Tokens) :=
  Parser.statements ts.length {} (StringCalls.Parser.kinds false ts)

end JsProof.Test262.StringLocaleLegacy
