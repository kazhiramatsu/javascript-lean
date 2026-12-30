import ObjectIntlSpeedInput
import ObjectIntlNumberUnitCompletion
import ObjectIntlBigDecimalOptions

/-!
ECMA-402 §§6.6, 16.1.1. The unit identifier is validated by the same
compound-unit decision as malformed identifiers. The option reads
include unitDisplay and retain the default maximum fraction digits.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Speed
open Values (Text)
open Sign (Site)
open Options (ascii)
open Digits.Access (literal peek)
set_option exponentiation.threshold 4096

def bag (u : UnitName) (w : Width) := literal [
  ("style",Sign.string "unit"),("unit",Sign.string u.label),("unitDisplay",Sign.string w.label)]

def tag (site : Site) := ascii site.tag

theorem requested (l : Site) :
    Language.Necessary (tag l) ∧ Canonical.normalized (tag l) = tag l ∧
    Sign.locale (tag l) = some l := by
  cases l <;> exact ⟨Canonical.envelope rfl,rfl,rfl⟩

def unitInput (u : UnitName) : NumberUnit.Input := ⟨.measure,none,some (ascii u.label)⟩

theorem sanctioned (u : UnitName) : NumberUnit.Executed (unitInput u) .ready := by
  apply NumberUnit.executes
  cases u <;> kernel_rfl

structure Settings (u : UnitName) (w : Width) : Prop where
  recognized : NumberUnit.Executed (unitInput u) .ready
  style : peek (bag u w) "style" = Sign.string "unit"
  unit : peek (bag u w) "unit" = Sign.string u.label
  display : peek (bag u w) "unitDisplay" = Sign.string w.label
  cash : peek (bag u w) "currency" = .undef
  sign : peek (bag u w) "signDisplay" = .undef
  source : Digits.Access.Read (bag u w) {}
  defaults : Digits.Evaluated {} .decimal (.ok Sign.Style.plain.slots)
  mode : Round.mode (peek (bag u w) "roundingMode") = some .halfExpand
  width : Round.width (peek (bag u w) "minimumIntegerDigits") = some 1
  standard : peek (bag u w) "notation" = .undef

theorem settings (u w) : Settings u w :=
  ⟨sanctioned u,rfl,rfl,rfl,rfl,rfl,Digits.Access.interpreted rfl,Digits.evaluated rfl,rfl,rfl,rfl⟩

end JsProof.Objects.Intl.Speed
