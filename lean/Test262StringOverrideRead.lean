import Test262StringOverrideRun

/-! Statically distinct temporary and result bindings. The property
read before the change, the assignment and its restoration must denote
the same owner. The receiver of String is parsed independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringHint.Parser (legal method)
open StringCreation.Parser (tests)

def owner : Reader Family
  | .word root :: .dot :: .word "prototype" :: .dot :: .word "toString" :: ts =>
    match root with
    | "Object" => some (.object,ts)
    | "Function" => some (.function,ts)
    | "Array" => some (.array,ts)
    | _ => none
  | _ => none

def input : Reader Family
  | .lc :: .rc :: xs => some (.object,xs)
  | .word "new" :: .word "Array" :: .lp :: .rp :: xs
  | .word "new" :: .word "Array" :: xs => some (.array,xs)
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: xs => some (.function,xs)
  | _ => none

def applied : Reader Bool
  | .word "new" :: .word "String" :: .lp :: xs => some (true,xs)
  | .word "String" :: .lp :: xs => some (false,xs)
  | _ => none

def program : Tokens → Option Program
  | .word "var" :: .word held :: .gt :: xs => do
    guard (legal held)
    let (site,.semi :: xs) ← owner xs | none
    let (dest,.gt :: xs) ← owner xs | none
    guard (site = dest)
    let (body,.semi :: .word "var" :: .word name :: .gt :: xs) ← method xs | none
    guard (legal name ∧ name ≠ held)
    let (construct,xs) ← applied xs
    let (family,.rp :: .semi :: xs) ← input xs | none
    let (restored,.gt :: .word other :: .semi :: xs) ← owner xs | none
    guard (restored = site ∧ other = held)
    let (checks,[]) ← tests name (xs.length+1) xs | none
    guard (!checks.isEmpty)
    return ⟨site,body,family,construct,checks⟩
  | _ => none

end Parser
def parse (ts : Lex.Tokens) := Parser.program (ts.map Lex.Token.kind)
end JsProof.Test262.StringOverride
