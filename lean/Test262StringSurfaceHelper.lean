import Test262StringSurface

/-! Complete Script check for the active property-helper profile. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringSurfaceHelper
abbrev lexAll := StringSurface.lexAll
abbrev Program := StringSurface.Program
abbrev parse := StringSurface.parseAs true
abbrev check := StringSurface.checkAs true
abbrev Verified := StringSurface.Valid true

theorem verified (ok : check p = true) : Verified p := StringSurface.valid ok

theorem only_helper (proof : Verified p) : ¬StringSurface.Verified p :=
  StringSurface.excludes proof

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : StringCreationScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified ok⟩

end JsProof.Test262.StringSurfaceHelper
