import Test262RegExpLegacyCompileRead

/-! Complete Script check for legacy RegExp compile realm restrictions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyCompile
def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringLiteralScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

def checkAt (o : Form) (p : Program) := decide (p.form = o) && check p

def PassAt (o : Form) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringLiteralScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.form = o ∧ Verified p

theorem pass_at {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool} {o : Form}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringLiteralScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : checkAt o program = true) : PassAt o strict (script strict src) := by
  have both := Bool.and_eq_true_iff.mp ok
  exact ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,
    of_decide_eq_true both.1,verified both.2⟩

end JsProof.Test262.RegExpLegacyCompile
