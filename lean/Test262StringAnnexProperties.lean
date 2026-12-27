import Test262StringAnnexSubstrRun

/-! The Annex B method, name and length have the usual default
built-in descriptors in a realm with this extension enabled. Only
the separate Annex B catalogue is visible to the assertion reader. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringAnnexProperties
open StringAnnexSubstr (entry table)
open Values

abbrev lexAll := Source.lexAll
abbrev parse := Properties.parse
abbrev Program := List Properties.Statement
def check := Properties.check (table true "String")

theorem descriptors (fn : Objects.ObjectId) :
    (Properties.Site.mk entry .method).descriptor fn = .data (.object fn) true false true ∧
    (Properties.Site.mk entry .length).descriptor fn =
      .data (.primitive (.number (.ofNat 2))) false false true ∧
    (Properties.Site.mk entry .name).descriptor fn =
      .data (.primitive (.text [115,117,98,115,116,114])) false false true :=
  ⟨rfl,rfl,rfl⟩

def Pass (strict : Bool) (effective : String) :=
  ∀ enabled : Bool, enabled = true → entry ∈ table enabled "String" ∧
    Properties.Pass (table enabled "String") strict effective

theorem pass {src header body : String} {ts : Source.Tokens} {ss : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some ss)
    (nonempty : ss ≠ []) (ok : check ss = true) (strict : Bool) :
    Pass strict (script strict src) := by
  rintro _ rfl
  exact ⟨(StringAnnexSubstr.table_at _).mpr rfl,
    Properties.pass _ bind comment tokens parsed nonempty ok strict⟩

end JsProof.Test262.StringAnnexProperties
