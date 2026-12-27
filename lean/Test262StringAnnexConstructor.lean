import Test262StringAnnexSubstrRun
import Test262Constructors

/-! The Annex B method has no [[Construct]]. Its use as a newTarget
and direct new reject at different gates. Bind both assertions to the
same single-entry method family in an enabled realm. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringAnnexConstructor
open StringAnnexSubstr (entry table)
open Constructors

abbrev lexAll := Arrow.lexAll
abbrev parse := Constructors.parse
abbrev Program := List Statement
def check := Constructors.check (table true)

theorem method :
    Constructors.lookup (table true "String") ["String","prototype","substr"] = some entry ∧
    ¬ Constructible (.method entry) ∧ HelperReturns (.method entry) false ∧
    reflectConstructGate .ordinary (.method entry) = .invalidNewTarget :=
  ⟨rfl,method_not_constructor _,helper_false _,reflect_rejects _⟩

def Pass (strict : Bool) (effective : String) :=
  ∀ enabled : Bool, enabled = true → entry ∈ table enabled "String" ∧
    Constructors.Pass (table enabled) strict effective

theorem pass {src header body : String} {ts : Tokens} {ss : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strict : Bool) :
    Pass strict (script strict src) := by
  rintro _ rfl
  exact ⟨(StringAnnexSubstr.table_at _).mpr rfl,
    Constructors.pass _ bind comment tokens parsed nonempty ok strict⟩

end JsProof.Test262.StringAnnexConstructor
