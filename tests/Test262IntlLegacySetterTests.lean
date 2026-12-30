import Test262IntlLegacySetter

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntlLegacySetter.Tests
open Objects.Intl.LegacyMatch
open Objects.RegExpLegacyAccess (Convert Name)

def first : Name := .capture .one
def extra : Setter.Overrides
  | .capture .one => some 35
  | n => n.setter

example : first.setter = none := rfl
example : (Setter.owner extra).own first.key =
    some (.accessor (some first.getter) (some 35) false true) := Setter.named extra first
example : (Setter.owner extra).own first.key ≠ some first.descriptor := by
  intro equal
  cases equal

example (cast : Convert Unit) : Read (Setter.alter extra (initial ())) cast 0 (some first) :=
  Setter.live extra (start ()).owner (start ()).reset cast _
example (cast : Convert Unit) : Equal (Setter.alter extra (initial ())) cast labels :=
  Setter.matched (start ()).toReady extra cast labels
example (cast : Convert Unit) : Equal (Setter.alter (fun _ => none) (initial ())) cast labels :=
  Setter.matched (start ()).toReady _ cast labels
example {mode raw} (checked : JsProof.Test262.IntlLegacyMatch.Pass mode raw) :
    Unchanged mode raw := transport checked

end JsProof.Test262.IntlLegacySetter.Tests

#print axioms JsProof.Test262.IntlLegacySetter.reset_reads
#print axioms JsProof.Test262.IntlLegacySetter.compared
#print axioms JsProof.Test262.IntlLegacySetter.transport
#print axioms JsProof.Objects.Intl.LegacyMatch.Setter.ordinary
#print axioms JsProof.Objects.Intl.LegacyMatch.Setter.reference
#print axioms JsProof.Objects.Intl.LegacyMatch.Setter.named
#print axioms JsProof.Objects.Intl.LegacyMatch.Setter.live
#print axioms JsProof.Objects.Intl.LegacyMatch.Setter.matched
#print axioms JsProof.Objects.Intl.LegacyMatch.Setter.saving
#print axioms JsProof.Objects.Intl.LegacyMatch.Setter.savedAll
