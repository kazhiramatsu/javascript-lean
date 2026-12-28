import Test262RegExpFunctionRead

/-! Complete Script with a source-text-sensitive argument. The same
body supplies the token stream, source span and execution witness. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFunction

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body a b ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ RegExpScan.lexCut a b body = .ok ts ∧
    parse body ts = some p ∧ Recorded body ts p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : RegExpScan.lexCut a b body = .ok ts) (parsed : parse body ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨header,body,a,b,ts,program,congrArg (script strict) bind,comment,tokens,parsed,
    recorded parsed,verified ok⟩

end JsProof.Test262.RegExpFunction
