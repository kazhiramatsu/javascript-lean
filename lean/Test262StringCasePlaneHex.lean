import Test262UnicodeSpelling
import Test262StringBracedDigits

/-! Invert the four-digit escape formatter with the generic lexical
HexDigits rule. Escapes concatenate by code unit, with no substitution
or interpretation of escape contents as new source characters. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePlane
open Values (Text)

open StringBraced (Digits)

theorem numeral : ∀ n < 16, StringBraced.digit (Unicode.digit n) = some n := by
  decide

theorem recover (n : Nat) : n / 16 * 16 + n % 16 = n := by
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem four {n : Nat} (h : n < 65536) : Digits 0 (Unicode.hex4 n []) n := by
  have a := numeral _ (Nat.mod_lt (n / 4096) (by decide))
  have b := numeral _ (Nat.mod_lt (n / 256) (by decide))
  have c := numeral _ (Nat.mod_lt (n / 16) (by decide))
  have d := numeral _ (Nat.mod_lt n (by decide))
  refine .more a (.more b (.more c (.more d ?_)))
  have top : (n / 4096) % 16 = n / 4096 :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
  have high : n / 4096 = n / 256 / 16 :=
    (Nat.div_div_eq_div_mul _ 256 16).symm
  have low : n / 256 = n / 16 / 16 :=
    (Nat.div_div_eq_div_mul _ 16 16).symm
  rw [Nat.zero_mul,Nat.zero_add,top,high,recover,low,recover,recover]
  exact .done

def escapes : Text → List Char
  | [] => []
  | u :: us => '\\' :: 'u' :: Unicode.hex4 u (escapes us)

inductive Decodes : List Char → Text → Prop
  | empty : Decodes [] []
  | next : ds.length = 4 → Digits 0 ds u → Decodes rest us →
      Decodes ('\\' :: 'u' :: (ds ++ rest)) (u :: us)

theorem decoded {text : Text} (valid : Text.Valid text) : Decodes (escapes text) text := by
  induction text with
  | nil => exact .empty
  | cons u us ih =>
    exact .next rfl (four (valid u (.head _))) (ih fun v h => valid v (.tail _ h))

def quoted (s : Text) := String.ofList ('"' :: (escapes s ++ ['"']))

def Quoted (x : String) (s : Text) : Prop :=
  ∃ ds, Decodes ds s ∧ x = String.ofList ('"' :: (ds ++ ['"']))

theorem literal {s : Text} (valid : Text.Valid s) : Quoted (quoted s) s :=
  ⟨_,decoded valid,rfl⟩

end JsProof.Test262.StringCasePlane
