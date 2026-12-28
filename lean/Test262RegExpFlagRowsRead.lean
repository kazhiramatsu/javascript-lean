import Test262RegExpFlagRowsRun
import Test262RegExpUnicodeScan
import Test262BigIntMethodRead

/-! The reader retains each flag string, including its original
order and any repeated code units. Both direct expressions and
assert.throws callbacks must construct exactly one empty pattern. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFlagRows
abbrev lexAll := RegExpUnicodeScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (close)

def creation : Reader Values.Text
  | .word "new" :: .word "RegExp" :: .lp :: .text [] :: .comma :: .text f :: .rp :: rest =>
      some (f,rest)
  | _ => none

def row : Reader Row
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "SyntaxError" ::
      .comma :: .lp :: .rp :: .word "=>" :: ts => do
    let (f,tail) ← creation ts
    return (.raises f,← close none tail)
  | ts => do
    let (f,.semi :: tail) ← creation ts | none
    return (.create f,tail)

def rows : Nat → Tokens → Option Program
  | _,[] => some []
  | n+1,ts => do
    let (head,tail) ← row ts
    return head :: (← rows n tail)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (!ts.isEmpty)
  Parser.rows ts.length (ts.map Lex.Token.kind)

theorem arrow (tail : List Char) :
    RegExpScan.atom false '=' ('>' :: tail) = some (.word "=>",2,tail) ∧
    RegExpScan.atom true '=' ('>' :: tail) = none := ⟨rfl,rfl⟩

end JsProof.Test262.RegExpFlagRows
