import Test262RegExpStatementRun
import Test262GlobalNames

/-! Parse in StatementList context, with a regexp lexical goal after
the closing brace of a block or declaration. The first item can never
be an object literal or function/class expression. Only simple ASCII
letter, digit and underscore atoms are admitted in the second item.
The expression inside a block may terminate at its closing brace. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpStatement
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Reader Tokens)

def blockEnd : Tokens → Option Tokens
  | .rc :: xs | .semi :: .rc :: xs => some xs
  | _ => none

def start : Reader Form
  | .lc :: .rc :: xs => some (.block,xs)
  | .lc :: .word k :: .colon :: .decimal n :: xs => do
    guard (identifier k && n ≤ 2^53)
    return (.label k n,← blockEnd xs)
  | .word "class" :: .word k :: .lc :: .rc :: xs => do
    guard (Realm.scriptIdentifier k)
    return (.classDecl k,xs)
  | .word "function" :: .word k :: .lp :: .rp :: .lc :: .rc :: xs => do
    guard (Realm.scriptIdentifier k)
    return (.functionDecl k,xs)
  | _ => none

def ordinary (c : Nat) :=
  decide (48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ c = 95 ∨ 97 ≤ c ∧ c ≤ 122)

def body (ts : Tokens) : Option Program := do
  let (f,[.word rx,.semi]) ← start ts | none
  let p ← RegExpModifier.spelling rx
  guard (p.pattern.all ordinary && (RegExpModifier.compile p).isSome)
  return ⟨f,p⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.body (ts.map Lex.Token.kind)

theorem labelled (valid : identifier k = true) (bound : n ≤ 2^53) (rest : TypedArrayBrands.Tokens) :
    Parser.start (.lc :: .word k :: .colon :: .decimal n :: .rc :: rest) =
      some (.label k n,rest) := by
  rw [Parser.start,valid,decide_eq_true bound];rfl

end JsProof.Test262.RegExpStatement
