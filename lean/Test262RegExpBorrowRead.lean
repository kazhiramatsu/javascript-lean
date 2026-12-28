import Test262RegExpBorrowTerms

/-! Two failure-reporting idioms. The candidate call must throw before
the enclosing Test262Error construction or the following throw executes.
The catch parameter cannot shadow either TypeError or assert. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.RegExpBorrow
abbrev lexAll := RegExpScan.lexAll
namespace Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open RegExpWord.Parser (fresh)
open BoxedMethod.Parser (literal)
open BigIntMethod.Parser (close)

def bare : Subject → Bool
  | .detached => true
  | _ => false

def call (b : Binding) : Reader Text
  | .word name :: .lp :: .text s :: .rp :: tail => do
    guard (name = b.name ∧ bare b.subject)
    return (s,tail)
  | .word name :: .dot :: .word fn :: .lp :: .text s :: .rp :: tail => do
    guard (name = b.name ∧ !bare b.subject ∧ RegExpCursor.method fn = some b.method)
    return (s,tail)
  | .word name :: .lb :: .text prop :: .rb :: .lp :: .text s :: .rp :: tail => do
    guard (name = b.name ∧ !bare b.subject ∧ b.method.target.1 = .string prop)
    return (s,tail)
  | _ => none

def attempt (b : Binding) : Reader Text
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .text _ ::
      .sign false :: .lp :: xs => do
    let (s,.rp :: .rp :: .semi :: .rc :: tail) ← call b xs | none
    return (s,tail)
  | ts => do
    let (s,.semi :: .word "throw" :: .word "new" :: .word "Test262Error" ::
        .lp :: .text _ :: .rp :: .semi :: .rc :: tail) ← call b ts | none
    return (s,tail)

def handler (b : Binding) : Tokens → Option Bool
  | .word "catch" :: .lp :: .word id :: .rp :: .lc :: .word "assert" ::
      .dot :: .word "sameValue" :: .lp :: .word ref :: .word "instanceof" ::
      .word "TypeError" :: .comma :: xs => do
    guard (fresh [b.name] id ∧ id = ref)
    let (.flag expected,tail) ← literal xs | none
    let .rc :: rest ← close none tail | none
    guard (finish b rest)
    return expected
  | _ => none

def read (ts : Tokens) : Option Program := do
  let (b,.word "try" :: .lc :: tail) ← declaration ts | none
  let (input,tail) ← attempt b tail
  return ⟨b.subject,b.method,input,← handler b tail⟩
end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpBorrow
