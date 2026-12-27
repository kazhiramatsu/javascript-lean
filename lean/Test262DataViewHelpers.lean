import Test262DataViewHelpersParse

/-! Source-level verdicts with a checked helper identity. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewHelpers

def check : Program → Bool
  | .test expected s => query expected s
  | .count c => counter c
  | .probe p => property p

def Passed : Program → Prop
  | .test expected s => Probed ∧ expected = true ∧ ∃ r, Created s r
  | .count c => Counted c
  | .probe p => ∃ r a b, Verified p r a b

theorem passed_iff : check p = true ↔ Passed p := by
  cases p with
  | test => exact query_iff
  | count => exact counter_iff
  | probe => exact property_iff

def Pass (helper : Helper) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.helper = helper ∧ Passed p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {helper : Helper}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.helper = helper) (ok : check program = true)
    (strict : Bool) : Pass helper strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,passed_iff.mp ok⟩

end JsProof.Test262.DataViewHelpers
