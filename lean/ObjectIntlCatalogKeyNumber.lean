import ObjectIntlCatalogKeyValue

/-!
The chosen Math.PI is the required binary64 value. Its decimal
is computed by the checked shortest formatter and parser.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Keys
open Values (Text)
open Options (ascii)

set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000

theorem pi_rendered :
    Test262.NumberText.render pi = some Atom.pi.spelling := by kernel_rfl

theorem rendered_number {n x} (ok : Test262.NumberText.render n = some x)
    (size : Strings.allowed x = true) :
    codec.asText (.primitive (.number n)) = some (.normal x) := by
  rw [Strings.Codec.asText,Strings.Codec.render]
  change (do
    let s ← Test262.NumberText.render n
    if Strings.allowed s then some (Completion.normal s) else none) = _
  rw [ok]
  change (if Strings.allowed x then some (Completion.normal x) else none) = _
  rw [ite_eq_left size]

theorem primitive (a : Atom) : codec.asText (native a) = some (.normal a.spelling) := by
  cases a
  case pi => exact rendered_number pi_rendered rfl
  all_goals kernel_rfl

theorem overlooked (a : Atom) : parseKind a.spelling = none := by cases a <;> kernel_rfl

theorem appended (a : Atom) (os : List Object) :
    appends (withTail os) a.value a.spelling :=
  ⟨native a,message a os,primitive a,by cases a <;> kernel_rfl⟩

end JsProof.Objects.Intl.Catalogue.Keys
