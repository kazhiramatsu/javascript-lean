import ObjectIntlExponentNotation

/-!
Quantify over all resolved symbols. The decimal and exponent each use
at most three records, well within the ordinary array-length boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Exponent
open Sign (numeral partition Parts Data)
open SignParts (rows)

theorem digitsBound (e : Int) : (digits e).length ≤ 3 := by
  rw [digits]
  dsimp only
  split <;> exact of_decide_eq_true rfl

theorem numeralBound (d : Data) (b : Round.Body) : (numeral d b).length ≤ 3 := by
  rw [numeral]
  split <;> exact of_decide_eq_true rfl

theorem bounded (d : Data) (s : Scale) (x : Input) :
    (rows (finish d s x)).length ≤ Arrays.maxLength := by
  cases x with
  | nan => exact SignParts.bounded d .plain .auto .nan
  | infinity b => exact SignParts.bounded d .plain .auto (.infinity b)
  | finite n =>
    obtain ⟨r,_,_,_,same⟩ := formatted d s n
    rw [same,rows,List.length_map,notationParts,List.length_append]
    exact Nat.le_trans (Nat.add_le_add (numeralBound d _) (digitsBound _)) (by decide)

end JsProof.Objects.Intl.Exponent
