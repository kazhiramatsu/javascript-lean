import Test262NumericUnitsDigit

/-!
The non-digit code unit invalidates the complete decimal. The longest preceding prefix already contains a complete nonempty exponent.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericUnits
open JsProof.Values
open NumericPrefix (Call Policy)
open NumericText (Digits digit scan power)
open NumericSpaces (Steps)

def exponent (u : Nat) : Text := [48,46,49,101,49,u]
def floating (u : Nat) : Call := ⟨.floating,.text (exponent u),none⟩

theorem no_power (ok : tests .floating u = true) : NumericText.power [101,49,u] = none := by
  have sc : NumericText.scan 10 0 0 [49,u] = ⟨1,1,[u]⟩ := by
    change NumericText.scan 10 1 1 [u] = _
    rw [NumericText.scan,decimal_boundary ok]
  rw [NumericText.power,show NumericText.sign [49,u] = (false,[49,u]) from rfl]
  dsimp only
  rw [sc]
  rfl

theorem no_decimal (ok : tests .floating u = true) : NumericText.decimal (exponent u) = none := by
  change ((NumericText.power [101,49,u]).bind (fun e =>
    some (NumericText.Literal.decimal false 1 (e-1+0)))) = none
  rw [no_power ok]
  rfl

theorem longest (ok : tests .floating u = true) :
    NumericPrefix.longest (exponent u) 6 = some (.decimal false 1 0) := by
  rw [NumericPrefix.longest,show (exponent u).take 6 = exponent u from rfl,no_decimal ok]
  rfl

theorem floating_value (ok : tests .floating u = true) :
    NumericPrefix.parseFloat (exponent u) = some (.ofNat 1) := by
  change NumericText.evaluate (NumericPrefix.longest (exponent u) 6) = _
  rw [longest ok]
  exact (show NumericText.evaluate (some (.decimal false 1 0)) = some (.ofNat 1) by kernel_rfl)

theorem floating_call (small : u < 65536) (ok : tests .floating u = true) (p : Policy) :
    (floating u).Effect p (.ofNat 1) := by
  have valid : Objects.Strings.allowed (exponent u) = true := by
    change (decide (u < 65536) && true && true) = true
    rw [decide_eq_true small]
    rfl
  have render : NumericPrefix.flat.codec.asText (.primitive (.text (exponent u))) =
      some (.normal (exponent u)) := by
    change (if Objects.Strings.allowed (exponent u) then some (Objects.Completion.normal (exponent u))
      else none) = _
    exact ite_eq_left valid
  apply NumericPrefix.Invoked.resume (s:=exponent u) (t:=NumericPrefix.empty)
    (Objects.Strings.Coerced.value (Objects.Conversion.Exotic.run_iff.mp rfl) render)
  exact .floating (NumericPrefix.parseFloat_iff.mp (floating_value ok))

end JsProof.Test262.NumericUnits
