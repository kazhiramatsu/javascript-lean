import Test262StringUnrelatedRun

/-! Complete Script check for a throwing getter at an unrelated well-known symbol. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringProtocolUnrelated
theorem distinct (ok : Verified p) :
    p.setup.property ≠ key p.setup p.first.call := by
  obtain ⟨_,_,_,_,calls,_,_⟩ := ok
  cases calls with
  | next first _ _ => exact first.1

theorem disjoint (ok : Verified p) : ¬StringEdition.Verified p := by
  rintro ⟨_,_,_,change,_⟩
  exact distinct ok change.2.2.1

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.StringProtocolUnrelated
