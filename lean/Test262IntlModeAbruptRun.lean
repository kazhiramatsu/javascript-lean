import Test262IntlModeAbruptRead
import Test262IntlModeAbruptConstruction

/-!
The first group reaches the spelling check, the last two inputs fail
during conversion. Quantify over every admissible starting symbol pool.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlModeAbrupt
open Values Objects


open GeneratorMeta (V)
open IntlInvalidOptions (Trial valid trial)

def verify (p : Program) :=
  !p.primitives.isEmpty && Strings.allowed p.description && p.primitives.all (valid mode)

inductive Ordered : List V → Prop where
  | done : Ordered []
  | next : Trial mode v false → Ordered vs → Ordered (v::vs)

theorem rejected {xs : List V} (ok : xs.all (valid mode) = true) : Ordered xs := by
  induction xs with
  | nil => exact .done
  | cons v vs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (trial ok.1 false) (ih ok.2)

structure Passed (p : Program) : Prop where
  tested : p.primitives.isEmpty = false
  range : Ordered p.primitives
  literal : Text.Representable p.description
  symbolic : ∀ pool, Symbols.Earlier pool →
    let id := Symbols.next pool
    Symbols.find (.localId 0 (some p.description)) (Symbols.replay pool [.create (some p.description)]) =
      some id ∧ (∀ w : Symbols.Constant, w.id ≠ id) ∧
    Strings.Coerced conversion (stage (.symbol id)) (.symbol id) .string conversion.codec.asText
      (.typeError,stage (.symbol id)) ∧ Failure (.symbol id) (.typeError,stage (.symbol id))
  callback : Thrown
  userFailure : Failure broken (cause (stage broken))

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1.1,rejected ok.2,Strings.allowed_iff.mp ok.1.2,?_,thrown,customError⟩
  intro pool live
  obtain ⟨find,distinct⟩ := newSymbol pool live p.description
  exact ⟨find,distinct,symbolic _,typeError _⟩

end JsProof.Test262.IntlModeAbrupt
