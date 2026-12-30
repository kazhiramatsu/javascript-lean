import ObjectIntlDateStylePrimitive

/-!
GetOption string membership uses complete UTF-16 units. GetNumberOption checks its lower and upper bounds before flooring. Undefined has no primitive conversion and yields an absent field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateStyle
open Values (Text Number)
open DateConflict (Input)
open Constraint (Bounded)
open Digits.Access (Walk peek)

def reading (k : Field) (x : Source) (e : Option Input) : Bool :=
  match e with
  | none => decide (x.value = Value.undef)
  | some (.string t) => decide (x.value ≠ Value.undef) &&
      DateConflict.allowed k.column.rule (.string t) &&
      decide (codec.asText x.returned = some (.normal t))
  | some (.number m) =>
    match codec.asNumber x.returned with
    | some (.normal n) =>
      decide (k = .digits ∧ x.value ≠ Value.undef) && Constraint.within 1 3 n &&
        decide (Digits.rounded n = m)
    | _ => false

inductive Selected (k : Field) (x : Source) : Option Input → Prop where
  | absent : x.value = .undef → Selected k x none
  | text {s : Text} : x.value ≠ .undef →
      DateConflict.Converted k.column.rule (DateConflict.txt s) →
      (∀ id, Strings.Coerced (ops id x) (memory k x) x.value .string codec.asText
        (.normal s,memory k x (calls x .string))) →
      Selected k x (some (.string s))
  | count {n : Number} : k = .digits → x.value ≠ .undef →
      (∀ id, Strings.Coerced (ops id x) (memory k x) x.value .number codec.asNumber
        (.normal n,memory k x (calls x .number))) →
      Bounded 1 3 n → Digits.rounded n = m →
      Selected k x (some (.number m))

theorem selected {k x e} (ok : reading k x e = true) : Selected k x e := by
  cases e with
  | none => exact .absent (of_decide_eq_true ok)
  | some item =>
    cases item with
    | string t =>
      rw [reading,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
      exact .text ok.1.1 (DateConflict.converted (x:=.string t) ok.1.2)
        (fun id => .value (primitive _ _ id _) ok.2)
    | number m =>
      rw [reading] at ok
      cases eq : codec.asNumber x.returned with
      | none => rw [eq] at ok; cases ok
      | some out =>
        rw [eq] at ok
        cases out <;> try cases ok
        rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
        exact .count ok.1.1.1 ok.1.1.2 (fun id => .value (primitive _ _ id _) eq)
          (Constraint.within_iff.mp ok.1.2) ok.2

end JsProof.Objects.Intl.DateStyle
