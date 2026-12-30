import Test262IntlConversionRead
import Test262IntlConstructionRealm
import Test262SymbolIdentity

/-!
The Symbol() value belongs to the fresh, non-well-known range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlConversion
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Intl.Options (valid admitted)
open Objects.Intl.Options.Coercion (Observed observed)
open IntlConstruction (bound Selected selected initial)

/-- The inline seed supplies the required type only on DisplayNames.
    No non-string service option is silently accepted. -/
def supported (p : Program) :=
  decide (p.service = .display ∧ p.omitted = false ∨
    p.service = .segmenter ∧ p.omitted = true ∧ p.inline = false)

def verify (p : Program) :=
  supported p && bound p.service (initial p.service) && valid p.service p.omitted &&
    admitted p.service p.field

structure Passed (p : Program) : Prop where
  scope : supported p = true
  chosen : Selected p.service (initial p.service)
  distinct : ∀ w, Symbols.Constant.id w ≠ Symbols.firstFree
  checks : Observed p.service p.omitted Symbols.Constant.toPrimitive.id
    Symbols.firstFree p.field p.inline

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1,selected ok.1.1.2,fun w => Symbols.fresh_distinct w _ (Nat.le_refl _),
    observed ok.1.2 ok.2 _ _ _⟩

end JsProof.Test262.IntlConversion
