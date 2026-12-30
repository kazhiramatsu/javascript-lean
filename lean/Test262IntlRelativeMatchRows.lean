import Test262IntlRelativeMatchLex
import Test262IntlRelativeMatchResult
import ObjectIntlBindingThree

/-!
For both pluralization and numeric inputs, normalize the two calls
independently. Equality of the resulting number distinguishes the
two zeros, as required for the choice of past or future patterns.
-/
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeMatch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open IntlRelative (Method toNumber toText seconds operations)
open Intl.Relative (heap number text singular)
open Intl.Options (ascii)

def three := number (.ofNat 3)

def aliases (unit : Text) :=
  Strings.allowed unit && Strings.allowed (unit ++ [115]) &&
    decide (singular unit = some unit) && decide (singular (unit ++ [115]) = some unit)

structure Alias (m : Method) (unit : Text) : Prop where
  real : unit ∈ Intl.Relative.names
  token : unit ++ ascii "s" = unit ++ [115]
  equal : Agrees m three (text (unit ++ [115])) three (text unit)

theorem alias (m : Method) {unit : Text} (ok : aliases unit = true) : Alias m unit := by
  rw [aliases,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ok
  have threeNum : Intl.Relative.Numeric operations heap three (.normal (.ofNat 3),heap) :=
    Strings.coerce_iff.mp (by rfl)
  have convert (s : Text) (ok : Strings.allowed s = true) :
      Intl.Relative.UnitText operations heap (text s) (.normal s,heap) := by
    apply Strings.coerce_iff.mp
    change (operations.codec.asText (text s)).map (fun result => (result,heap)) = _
    have result : operations.codec.asText (text s) = some (.normal s) := by
      change (do
        let y ← some s
        if Strings.allowed y then some (.normal y) else none) = (some (Completion.normal s))
      dsimp only [Bind.bind,Option.bind]
      rw [ok]
      rfl
    rw [result]
    rfl
  exact ⟨(Intl.Relative.recognized ok.1.2).1,rfl,
    agrees (accepted m threeNum (convert _ ok.1.1.2) rfl ok.2)
      (accepted m threeNum (convert _ ok.1.1.1) rfl ok.1.2)⟩

def label (r : Trial) : Option Text :=
  match r.label with
  | some s => some s
  | none => toText r.input

def converts (r : Trial) :=
  decide (toNumber r.input = some r.expected) && r.expected.isFinite &&
    (label r).isSome && (IntlLocaleRange.codec.number r.expected).isSome

def Bound (r : Trial) :=
  match r.label with
  | none => (∀ sym, Intl.Options.Triple.Short sym r.input.value (number r.expected)) ∧
      ∃ s, Intl.Relative.UnitText operations heap r.input.value (.normal s,heap)
  | some s => ∀ sym, Intl.Options.Triple.Full sym r.input.value (number r.expected) (text s)

structure Converted (m : Method) (r : Trial) : Prop where
  bound : Bound r
  spelling : IntlLocaleRange.codec.number r.expected = some (NumberText.spelling r.expected)
  equal : Agrees m r.input.value seconds (number r.expected) seconds

theorem row (m : Method) {r : Trial} (ok : converts r = true) : Converted m r := by
  rw [converts,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  have unit : Intl.Relative.UnitText operations heap seconds (.normal (ascii "second"),heap) :=
    Strings.coerce_iff.mp (by rfl)
  have expected : Intl.Relative.Numeric operations heap (number r.expected) (.normal r.expected,heap) :=
    Strings.coerce_iff.mp (by rfl)
  have found : singular (ascii "second") = some (ascii "second") := rfl
  refine ⟨?_,?_,agrees (accepted m (IntlRelative.converted ok.1.1.1) unit ok.1.1.2 found)
    (accepted m expected unit ok.1.1.2 found)⟩
  · have txt := ok.1.2
    rw [Bound]
    cases h : r.label with
    | some s => exact fun sym => Intl.Options.Triple.full sym _ _ _
    | none =>
      rw [label,h] at txt
      change (toText r.input).isSome = true at txt
      cases actual : toText r.input with
      | none => rw [actual] at txt; cases txt
      | some s =>
        exact ⟨fun sym => Intl.Options.Triple.short sym _ _,s,IntlRelative.rendered actual⟩
  · have spell := ok.2
    cases actual : IntlLocaleRange.codec.number r.expected with
    | none => rw [actual] at spell; cases spell
    | some s => exact congrArg some (IntlLocaleRange.number_read actual).1

end JsProof.Test262.IntlRelativeMatch
