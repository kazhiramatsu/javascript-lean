import Test262TypedArrayOrdinaryParse
import Test262TypedArrayOrdinaryRun

/-! Bind the full source to the typed-array read proof. The host
capability is selected independently by the loader. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayOrdinary

def Pass (detach : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.detach = detach ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {detach : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.detach = detach) (ok : check program = true)
    (strict : Bool) : Pass detach strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,verified_iff.mp ok⟩

end JsProof.Test262.TypedArrayOrdinary
