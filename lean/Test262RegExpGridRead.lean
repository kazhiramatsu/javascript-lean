import Test262RegExpGridTerms
import Test262GlobalNames

/-! No lexical shadowing, extra effects or hidden mismatches in the
loop condition, subscript receivers, subscript indices or increment.
The scanner rejects newlines before postfix ++. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpGrid
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)

def declarator (table index : String) (j : Nat) : Reader String
  | .word name :: .gt :: .word receiver :: .lb :: .word sub :: .rb ::
      .lb :: .decimal column :: .rb :: xs => do
    guard (Realm.scriptIdentifier name ∧ receiver = table ∧ sub = index ∧ column = j)
    return (name,xs)
  | _ => none

def header (table : String) : Reader Names
  | .word "for" :: .lp :: .word "var" :: .word i :: .gt :: .decimal 0 :: .semi ::
    .word left :: .logical .coalesce :: .word right :: .dot :: .word "length" :: .semi ::
    .word target :: .question :: .rp :: .lc :: .word "var" :: xs => do
    guard (Realm.scriptIdentifier i ∧ i ≠ table ∧ left = i ∧ right = table ∧ target = i)
    let (a,.comma :: xs) ← declarator table i 0 xs | none
    let (b,.semi :: xs) ← declarator table i 1 xs | none
    guard (a ≠ b ∧ a ≠ table ∧ a ≠ i ∧ b ≠ table ∧ b ≠ i)
    return (⟨table,i,a,b⟩,xs)
  | _ => none

def scriptBody (ts : Tokens) : Option Program := do
  let (pre,.word "var" :: .word table :: .gt :: .lb :: xs) ← sequence [] ts.length ts | none
  guard (Realm.scriptIdentifier table)
  let (ps,.semi :: xs) ← entries xs.length xs | none
  guard (!ps.isEmpty && ps.length ≤ 32)
  let (n,xs) ← header table xs
  let (body,[.rc]) ← sequence [n.first,n.second] xs.length xs | none
  guard (!body.isEmpty)
  return ⟨n,pre,ps,body⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.scriptBody (ts.map Lex.Token.kind)

theorem postfix_line (cs : List Char) :
    RegExpScan.atom true '+' ('+' :: cs) = none ∧
    RegExpScan.atom false '+' ('+' :: cs) = some (.question,2,cs) := ⟨rfl,rfl⟩

end JsProof.Test262.RegExpGrid
