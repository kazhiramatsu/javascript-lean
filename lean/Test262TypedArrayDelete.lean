import Test262TypedArrayDeleteParse

/-! Profiles select the Script mode explicitly. With two-mode scripts
the kernel checks both outcomes. Each theorem carries the exact source
and chosen detach capability. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayDelete

def Pass (host strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.detach = host ∧ Verified strict p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {host strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.detach = host) (ok : check strict program = true) :
    Pass host strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,uses,verified_iff.mp ok⟩

theorem pass_both {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {host : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.detach = host) (sloppy : check false program = true)
    (strict : check true program = true) (mode : Bool) : Pass host mode (script mode src) := by
  cases mode with
  | false => exact pass_cut bind comment tokens parsed uses sloppy
  | true => exact pass_cut bind comment tokens parsed uses strict

end JsProof.Test262.TypedArrayDelete
