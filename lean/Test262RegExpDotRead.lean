import Test262RegExpDotRun
import Test262RegExpModifierRead

/-! A for-of statement over a dense pair of literal patterns.
A single let binding is introduced afresh for each iteration. Only
test on that binding can occur inside an assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDot
open TypedArrayBrands (Tokens)
open RegExpModifier.Parser (queries)
open RegExpContext.Syntax (flags)

abbrev lexAll := RegExpUnicodeScan.lexAll

def pattern (s : String) : Option Literal := do
  let '/' :: '^' :: '.' :: '$' :: '/' :: fs := bytes s | none
  guard (flags (bytes "ums") fs)
  return ⟨fs.map Char.toNat⟩

def tests : List RegExpModifier.Query → Option (List Query)
  | [] => some []
  | .test s expected :: qs => do
    guard (Objects.RegExpDot.admitted s)
    return ⟨s,expected⟩ :: (← tests qs)
  | _ => none

def read : Tokens → Option Program
  | .word "for" :: .lp :: .word "let" :: .word name :: .word "of" :: .lb ::
      .word x :: .comma :: .word y :: .rb :: .rp :: .lc :: ts => do
    guard (RegExpWord.Parser.fresh [] name)
    let (qs,[.rc]) ← queries name ts.length ts | none
    guard (!qs.isEmpty)
    return ⟨← pattern x,← pattern y,← tests qs⟩
  | _ => none

def parse (ts : Lex.Tokens) := read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpDot
