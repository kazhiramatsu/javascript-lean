import Test262RegExpCopyInput

/-! An inline original or one immediately preceding binding.
A named original and its copy must have distinct unshadowed names.
Unicode is permitted in quoted arguments, with UTF-16 matching. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCopy
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open RegExpModifier.Parser (blocks queries)
open RegExpWord.Parser (fresh)
open TypedArrayBrands (Tokens)

def named : Tokens → Option Program
  | .word "var" :: .word first :: .gt :: ts => do
    guard (fresh ["RegExp","undefined"] first)
    let (s,.semi :: .word "var" :: .word second :: .gt :: .word "new" ::
      .word "RegExp" :: .lp :: .word name :: ts) ← origin ts | none
    guard (name = first ∧ fresh ["RegExp","undefined",first] second)
    let (x,.semi :: ts) ← target s ts | none
    let (qs,[]) ← queries second ts.length ts | none
    guard (!qs.isEmpty)
    return [⟨x,qs⟩]
  | _ => none

def read (ts : Tokens) : Option Program := do
  guard (!ts.isEmpty)
  named ts <|> blocks anonymous Case.mk ts.length ["undefined"] ts

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpCopy
