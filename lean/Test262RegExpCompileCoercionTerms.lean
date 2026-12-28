import Test262RegExpCompileCoercionRun

/-! Only an exact non-shadowing set of declarations is admitted.
The ordinary toString function has no parameters and throws a fresh
Test262Error. Its restricted throw token is checked by the scanner. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpCompileCoercion.Parser
open RegExpRecompile.Parser (literal legal)
open RegExpSetSite (Literal)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close blockEnd)

def poison : Reader String
  | .word "var" :: .word name :: .gt :: .lc :: .word "toString" :: .colon ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let .rc :: .semi :: tail ← StringHook.Parser.thrower xs | none
    return (name,tail)
  | _ => none

def setup : Reader Setup
  | .word "var" :: .word sym :: .gt :: .word "Symbol" :: .lp :: .text [] :: .rp :: .semi ::
    .word "var" :: .word k :: .gt :: .word rx :: .semi :: xs => do
    let (name,tail) ← poison xs
    guard (legal sym && legal k && legal name &&
      ![sym,k,name].contains "Test262Error" && decide (sym ≠ k ∧ sym ≠ name ∧ k ≠ name))
    return (⟨sym,k,← literal rx,name⟩,tail)
  | _ => none

def input (s : Setup) : Reader Operand
  | .text x :: rest => some (.text x,rest)
  | .word "undefined" :: rest => some (.absent,rest)
  | .word j :: rest => do
    if j = s.symbol then return (.symbol,rest)
    if j = s.poison then return (.poison,rest)
    none
  | _ => none

def flags (s : Setup) : Reader Operand
  | .rp :: xs => some (.absent,xs)
  | .comma :: xs => do
    let (v,.rp :: tail) ← input s xs | none
    return (v,tail)
  | _ => none

def goal : String → Option Goal
  | "Test262Error" => some .harness
  | "TypeError" => some .typeError
  | "SyntaxError" => some .syntaxError
  | _ => none

def receiver (s : Setup) (k : String) : Option (Option Literal) := do
  if k = s.subject then return none
  return some (← literal k)

def thrown (s : Setup) : Reader Command
  | .word err :: .comma :: .word "function" :: .lp :: .rp :: .lc ::
      .word k :: .dot :: .word "compile" :: .lp :: xs => do
    let g ← goal err
    let r ← receiver s k
    let (p,rest) ← input s xs
    let (f,more) ← flags s rest
    return (.fail ⟨g,r,p,f⟩,← close none (← blockEnd more))
  | _ => none

end JsProof.Test262.RegExpCompileCoercion.Parser
