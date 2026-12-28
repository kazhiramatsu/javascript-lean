import Test262RegExpStatementEvalRun

/-! The outer direct eval must supply a single String literal.
The second initializer is independent of any inner labelled value.
No rendering of the RegExp object's source is assumed. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpStatementEval
abbrev lexAll := RegExpUnicodeScan.lexAll
namespace Parser
open TypedArrayBrands (Tokens)

def scriptBody : Tokens → Option Program
  | [.word "var",.word target,.gt,.word "eval",.lp,.text src,.rp,.semi,
      .word "var",.word other,.gt,.decimal value,.semi] => do
    guard (target ≠ other ∧ Realm.scriptIdentifier target ∧ Realm.scriptIdentifier other ∧
      value ≤ 2^53)
    guard ((readScript src).isSome)
    return ⟨target,src,other,value⟩
  | _ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.scriptBody (ts.map Lex.Token.kind)

end JsProof.Test262.RegExpStatementEval
