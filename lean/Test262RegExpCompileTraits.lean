import Test262Properties

/-! For a host implementing ECMA-262 (2025) Annex B.2.4.1, compile
has two required parameters. The intrinsic's own name and length and
the holder's data property follow the ordinary defaults of §18.
Keep this table separate from the unconditional library. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegExpCompileTraits

def annexB : Properties.Table :=
  [⟨["RegExp","prototype"],"compile","compile",2⟩]

abbrev lexAll := Values.Source.lexAll
abbrev parse := Properties.parse
abbrev check := Properties.check annexB
abbrev Pass := Properties.Pass annexB

theorem completes (ss : List Properties.Statement) :
    check ss = true ↔ Properties.Completes annexB ss :=
  Properties.completes_iff annexB ss

theorem pass {src header body : String} {ts : Values.Source.Tokens}
    {ss : List Properties.Statement}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (ok : check ss = true) (strict : Bool) : Pass strict (script strict src) := by
  have nonempty : ss ≠ [] := by intro h; cases h; cases ok
  exact Properties.pass annexB bind comment tokens parsed nonempty ok strict

end JsProof.Test262.RegExpCompileTraits
