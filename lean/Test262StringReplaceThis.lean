import Test262StringReplaceThisRead

/-! Complete Script check for ordinary replace callback receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceThis
def Pass (strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ a b ts p, LexedWith (lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (raw : plain body = true) (tokens : RegExpScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass false (script false src) :=
  ⟨rfl,a,b,ts,program,lexedWith (lexCut a b) bind comment
    (by rw [lexCut,ite_eq_left raw]; exact tokens) false,parsed,verified ok⟩

end JsProof.Test262.StringReplaceThis
