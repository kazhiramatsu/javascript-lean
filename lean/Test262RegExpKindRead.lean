import Test262RegExpKindQuery

/-! A call needs its trailing empty argument list. An outer new
whose operand starts with RegExp would bind the first argument list
to that constructor itself. Exclude that ambiguous alternative.
An inner new or a RegExp literal can be the non-constructor target. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpKind
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open RegExpCopy.Parser (origin)
open TypedArrayBrands (Tokens Reader)

def call (ts : Tokens) : Option (Target × Tokens) := do
  let (s,.lp :: .rp :: tail) ← origin ts | none
  return (.attempt s .call,tail)

def construct : Reader Target
  | .word "new" :: .word "RegExp" :: _ => none
  | .word "new" :: ts => do
    let (s,tail) ← origin ts
    let rest := match tail with
      | .lp :: .rp :: xs => xs
      | xs => xs
    return (.attempt s .construct,rest)
  | _ => none

def handler (x : Target) : Tokens → Option Program
  | .rp :: .rp :: .semi :: .rc :: .word "catch" :: .lp :: .word name :: .rp :: .lc :: tail =>
    named name x true tail
  | _ => none

def read : Tokens → Option Program
  | .word "try" :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: .text _ :: .sign false :: .lp :: ts => do
    let (x,tail) ← call ts <|> construct ts
    handler x tail
  | .word "var" :: .word name :: .gt :: ts => do
    let (s,.semi :: tail) ← origin ts | none
    named name (.receiver s) false tail
  | ts => do
    let ((name,q),tail) ← assertion ts
    return ⟨.intrinsic (← family name),q :: (← queries name false tail.length tail)⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpKind
