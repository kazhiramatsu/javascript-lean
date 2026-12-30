import Test262ObjectValues
import ObjectArrayLiteralIterator
import Test262TypedLocaleResizeDigits

/-!
Destructuring produces pairs or triples of numeric bindings. Only one-digit decimal values are admitted. NumberText justifies the independent rendering of every operand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorRows
open Objects
open Values (Text Number)
open GeneratorMeta (V num Store key)

structure Row where
  a : Nat
  b : Nat
  c : Option Nat
  deriving Lean.ToExpr, Repr

def Row.fields (r : Row) : List V :=
  match r.c with
  | none => [num r.a,num r.b]
  | some c => [num r.a,num r.b,num c]

theorem Row.bounded (r : Row) : r.fields.length ≤ Arrays.maxLength := by
  obtain ⟨a,b,_|c⟩ := r
  · exact (show 2 ≤ Arrays.maxLength by decide)
  · exact (show 3 ≤ Arrays.maxLength by decide)

def Row.valid (triple : Bool) (r : Row) :=
  decide (r.a < 10) && decide (r.b < 10) &&
    match r.c with
    | none => !triple
    | some c => triple && decide (c < 10)

def valid (triple : Bool) : List Row → Bool
  | [] => true
  | r::rs => r.valid triple && valid triple rs

def Row.text (r : Row) : Text :=
  [48+r.a,44,48+r.b] ++ (match r.c with | none => [] | some c => [44,48+c]) ++ [59]

def joined : List Row → Text
  | [] => []
  | r::rs => r.text ++ joined rs

def Digit (i : Nat) := NumberText.render (.ofNat i) = some [48+i]

theorem digit {i : Nat} (small : i < 10) : Digit i := by
  rw [Digit,TypedLocaleResize.digits i (Nat.lt_trans small (by decide)),
    TypedLocaleResize.decimal,ite_eq_left small]

def Converted (triple : Bool) (r : Row) :=
  Digit r.a ∧ Digit r.b ∧ r.c.isSome = triple ∧
  (∀ n, r.c = some n → Digit n)

theorem converted {r : Row} {triple} (ok : r.valid triple = true) :
    Converted triple r := by
  obtain ⟨a,b,c⟩ := r
  cases c with
  | none =>
    simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    exact ⟨digit ok.1.1,digit ok.1.2,ok.2.symm,fun _ e => nomatch e⟩
  | some c =>
    simp only [Row.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨digit ok.1.1,digit ok.1.2,ok.2.1.symm,?_⟩
    intro n e; cases e; exact digit ok.2.2

-- Left-associative + sees a string as its second operand. All later
-- additions concatenate strings. actual starts at the empty string.
inductive Prints (triple : Bool) : List Row → Text → Text → Prop where
  | nil : Prints triple [] s s
  | step : Converted triple r → Prints triple rs (s ++ r.text) t → Prints triple (r::rs) s t

theorem prints {triple rs} (ok : valid triple rs = true) (s : Text) :
    Prints triple rs s (s ++ joined rs) := by
  induction rs generalizing s with
  | nil => rw [joined,List.append_nil]; exact .nil
  | cons r rs ih =>
    rw [valid,Bool.and_eq_true] at ok
    rw [joined,← List.append_assoc]
    exact .step (converted ok.1) (ih ok.2 _)

theorem Prints.result {triple rs s t} (h : Prints triple rs s t) : t = s ++ joined rs := by
  induction h with
  | nil => exact (List.append_nil _).symm
  | step _ _ ih => rw [ih,List.append_assoc,joined]

end JsProof.Test262.SmGeneratorRows
