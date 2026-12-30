import Test262IntlDigitCoercionConversion

/-!
A finite lemma about the standard fifteen increments avoids redoing
binary64 decimal layout inside each constructor iteration. No source
values or expected outcomes are baked into the arithmetic relation.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitCoercion
open Values Objects


open Objects.Intl.Digits.Operand
open Intl.Digits (check Evaluated)
open IntlLocaleRange (codec)
open ArrayCallback (indexValue)

def printable (x : Source) :=
  match codec.asText x.primitive with
  | some (.normal s) => decide (s.length ≤ 100)
  | _ => false

def digits (m : Mode) (x : Source) :=
  match check (x.code m) .decimal with
  | .ok slots => decide (slots.step = x.step)
  | _ => false

def regular (n : Nat) := printable (.amount n) && digits .increment (.amount n)

theorem table : Intl.Digits.increments.all regular = true := by kernel_rfl

theorem valid {m x} (ok : accepts m x = true) :
    printable x = true ∧ digits m x = true := by
  cases x with
  | amount n =>
    rw [accepts,Bool.and_eq_true,decide_eq_true_eq,Intl.Digits.listed] at ok
    rw [ok.1]
    exact Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp table n ok.2)
  | _ =>
    cases m <;> first | cases ok; done | constructor <;> kernel_rfl

theorem rendered {m x} (ok : accepts m x = true) :
    ∃ s, codec.asText x.primitive = some (.normal s) ∧ Text.Representable s ∧ s.length ≤ 100 := by
  have yes := (valid ok).1
  rw [printable] at yes
  split at yes
  next s eq => exact ⟨_,eq,Strings.rendered eq,of_decide_eq_true yes⟩
  next => contradiction

theorem computed {m x} (ok : accepts m x = true) :
    ∃ parts, Evaluated (x.code m) .decimal (.ok parts) ∧ parts.step = x.step := by
  have yes := (valid ok).2
  rw [digits] at yes
  split at yes
  next slots eq => exact ⟨slots,Intl.Digits.evaluated eq,of_decide_eq_true yes⟩
  next => contradiction

end JsProof.Test262.IntlDigitCoercion
