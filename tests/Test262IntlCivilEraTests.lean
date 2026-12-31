import Test262IntlCivilEra

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace EraControls
open JsProof.Test262 JsProof.Objects
open Intl.CivilEra Intl.Options
example : check .unique ⟨.fixed .civil,[.y2025,.y600]⟩ = true := by kernel_rfl
example : check .unique ⟨.fixed .civil,[.y600,.y600]⟩ = false := by kernel_rfl
example : check .constant ⟨.fixed .civil,[.y2025,.y600]⟩ = false := by kernel_rfl
example : check .unique ⟨.fixed .japanese,[.y1900,.y1920,.y1930]⟩ = true := by kernel_rfl
example : check .bridge (via [.ym100,.y0,.y600]) = true := by kernel_rfl
example : code (.fixed .roc) .y1900 = some "broc" := by kernel_rfl
example : code (.fixed .ethiopic) .y0 = some "aa" := by kernel_rfl
example : code (.fixed .coptic) .y250 = some "am" := by kernel_rfl
example : Prefix gregory civil (ascii "duplicate") := prefixOf (by decide)
example : firstPair [civil,gregory] = false := by kernel_rfl
example : (collect [] [ascii "aa",ascii "bb",ascii "aa"]).length = 2 := by kernel_rfl
example : FirstDifference [gregory,civil] := difference (by kernel_rfl)
example : (Year.read 42).isNone = true := by kernel_rfl
end EraControls

#print axioms JsProof.Test262.IntlCivilEra.passBoth
#print axioms JsProof.Objects.Intl.CivilEra.set
#print axioms JsProof.Objects.Intl.CivilEra.converted
#print axioms JsProof.Objects.Intl.CivilEra.before
#print axioms JsProof.Objects.Intl.CivilEra.after
#print axioms JsProof.Objects.Intl.CivilEra.cardinality
#print axioms JsProof.Objects.Intl.CivilEra.assertions
#print axioms JsProof.Objects.Intl.CivilEra.collapsed
#print axioms JsProof.Objects.Intl.CivilEra.prefixOf
#print axioms JsProof.Objects.Intl.CivilEra.difference
#print axioms JsProof.Objects.Intl.CivilEra.observes
#print axioms JsProof.Objects.Intl.CivilEra.holds
#print axioms JsProof.Objects.Intl.CivilEra.verified
