import Test262RegExpUnicodeFlagTerms

/-! Internal Unicode matching and public Unicode advancement may
differ. Here full-Unicode literals are non-global to avoid asking
for an empty match from the middle of a pair after a public override.
Legacy global literals use their code-unit matcher throughout. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpUnicodeFlag
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open RegExpParts.Parser (fixed)

def pattern (word : String) : Option RegExpSyntax.Literal := do
  let p ← RegExpUnicodeLiteral.read true word <|> RegExpUnicodeLiteral.read false word
  guard (!(p.parsed.code.global && full p.parsed))
  return p.parsed

def update (name : String) : Reader Statement
  | .word ref :: .gt :: .word word :: .semi :: xs => do
    guard (ref = name)
    return (.literal (← pattern word),xs)
  | _ => none

def one (name : String) (ts : Tokens) :=
  descriptor name ts <|> update name ts <|> assignTo name ts <|> observe name ts

def body (name : String) : Nat → Tokens → Option (List Statement)
  | _,[] => some []
  | k+1,ts => do
    let (s,tail) ← one name ts
    return s :: (← body name k tail)
  | _,_ => none

def observed : Statement → Bool
  | .observe .. => true
  | _ => false

def read : Tokens → Option Program
  | .word "var" :: .word name :: xs => do
    guard (fresh fixed name)
    let ts ← match xs with
      | .semi :: tail => some tail
      | .gt :: _ => some (.word name :: xs)
      | _ => none
    let commands ← body name ts.length ts
    guard (commands.any observed)
    return ⟨name,commands⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpUnicodeFlag
