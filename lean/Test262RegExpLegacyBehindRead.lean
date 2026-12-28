import Test262RegExpLegacyBehindRun
import Test262RegExpUnicodeScan

/-! B.1.2.9. The non-Unicode grammar starts with named references
disabled. A lookbehind opening is an Assertion, not a GroupSpecifier.
No accepted atom below introduces a capture, so there is no second
parse with named captures enabled. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpLegacyBehind
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open Values (Text)
open RegExpSyntax (Chars Reader)
open Objects.RegExpLiteralBehind (Rule)
open BigIntMethod.Parser (close)
open TypedArrayBrands (Tokens)

def one : Reader Nat
  | [] => none
  | '\\' :: c :: cs => do
    guard (c != 'b' && c != 'B')
    let (.atom (.literal n),xs) ← RegExpLegacy.character false false (c :: cs) | none
    return (n,xs)
  | c :: cs => do
    guard (!(bytes "^$.*+?()[]{}|\\").contains c)
    return (c.toNat,cs)

def word : Nat → Reader Text
  | _,[] => some ([],[])
  | _,'(' :: xs => some ([], '(' :: xs)
  | _,')' :: xs => some ([], ')' :: xs)
  | k+1,xs => do
    let (c,xs) ← one xs
    let (cs,tail) ← word k xs
    return (c :: cs,tail)
  | 0,_ => none

def literal (spelling : String) : Option Rule := do
  let '/' :: body := bytes spelling | none
  let '/' :: rev := body.reverse | none
  let cs := rev.reverse
  guard (cs.length ≤ 160 && cs.all fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '/')
  let (lhs,'(' :: '?' :: '<' :: b :: ts) ← word cs.length cs | none
  guard (b = '=' ∨ b = '!')
  let (past,')' :: ts) ← word ts.length ts | none
  let (rhs,[]) ← word ts.length ts | none
  return ⟨lhs,decide (b = '='),past,rhs⟩

def call (truth : Bool) : Tokens → Option (Row × Tokens)
  | .word rx :: .dot :: .word "test" :: .lp :: .text s :: .rp :: xs => do
    return (⟨← literal rx,s,truth⟩,← close none xs)
  | _ => none

def read : Nat → Tokens → Option Program
  | _,[] => some []
  | k+1,.word "assert" :: .lp :: xs => do
    let (truth,ts) := match xs with
      | .bang :: tail => (false,tail)
      | _ => (true,xs)
    let (r,tail) ← call truth ts
    return r :: (← read k tail)
  | _,_ => none
end Parser

theorem Parser.identity_k (xs : RegExpSyntax.Chars) :
    Parser.one ('\\' :: 'k' :: xs) = some (107,xs) := rfl

theorem Parser.named_mode (xs : RegExpSyntax.Chars) :
    RegExpLegacy.character false true ('k' :: xs) = none := rfl

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.read ts.length (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpLegacyBehind
