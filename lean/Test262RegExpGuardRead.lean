import Test262RegExpGuardTerms

/-! Only complete exec statements with explicit semicolons.
Construction before a member access needs parentheses or an
explicit argument list. Never parse new RegExp.exec(...) as a
call on a freshly allocated receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGuard
abbrev lexAll := RegExpGuardScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open RegExpCopy.Parser (origin)
open RegExpIdentity.Parser (localName)
open RegExpModifier (Source)

def receiver : Reader Source
  | .lp :: ts => do
    let (s,.rp :: tail) ← origin ts | none
    return (s,tail)
  | .word "new" :: .word "RegExp" :: .lp :: ts =>
    origin (.word "new" :: .word "RegExp" :: .lp :: ts)
  | .word "new" :: _ => none
  | ts => origin ts

def row : Reader Row
  | .word "var" :: .word name :: .gt :: ts => do
    guard (localName [] name)
    let (s,.dot :: .word "exec" :: .lp :: .text input :: .rp :: .semi :: xs) ←
      receiver ts | none
    let (qs,tail) ← probes name xs.length xs
    guard (!qs.isEmpty)
    return (⟨s,input,qs⟩,tail)
  | _ => none

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | k+1,ts => do
    let (x,rest) ← row ts
    return x :: (← rows k rest)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty && ts.all RegExpExecArguments.Parser.permitted)
  Parser.rows ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpGuard
