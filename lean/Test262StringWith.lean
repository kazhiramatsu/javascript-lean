import Test262StringWithRead

/-! Complete Script check for a sloppy with statement. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringWith
def Pass (strict : Bool) (effective : String) : Prop :=
  strict = false ∧ ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringCreationScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass false (script false src) :=
  ⟨rfl,a,b,ts,program,lexedWith _ bind comment tokens false,parsed,verified ok⟩

theorem strict_excluded (s : String) : ¬Pass true s := fun ok => Bool.noConfusion ok.1

end JsProof.Test262.StringWith
