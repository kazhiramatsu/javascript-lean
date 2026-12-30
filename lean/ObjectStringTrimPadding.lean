import ObjectStringTrim

/-! Trimming an arbitrary left and right run of ECMAScript whitespace
preserves the body, including any interior whitespace. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Trimming
open Values (Text)
open Test262.NumericText (space)

theorem padded_leading {pad s t : Text} (valid : pad.all space = true)
    (endpoints : Leading s t) : Leading (pad ++ s) t := by
  induction pad with
  | nil => exact endpoints
  | cons c rest ih =>
    obtain ⟨one,others⟩ := Bool.and_eq_true_iff.mp valid
    exact .skip one (ih others)

theorem blank {s : Text} (valid : s.all space = true) : strip .both s = [] := by
  have start := padded_leading valid .empty
  rw [List.append_nil] at start
  exact strip_iff.mpr ⟨[],start,.empty⟩

theorem same_body {s tail : Text} (ne : s ≠ []) (left : Leading s s) :
    Leading (s ++ tail) (s ++ tail) := by
  cases s with
  | nil => exact False.elim (ne rfl)
  | cons a rest =>
    have fixed := left.eq
    rw [List.dropWhile_cons] at fixed
    split at fixed
    next =>
      have short := (leading rest).size
      rw [fixed,List.length_cons] at short
      exact False.elim (Nat.not_succ_le_self _ short)
    next notSpace => exact .stop (Bool.eq_false_iff.mpr notSpace)

theorem padding {left right body : Text} (first : left.all space = true)
    (last : right.reverse.all space = true) (has : body ≠ [])
    (beginning : Leading body body) (ending : Leading body.reverse body.reverse) :
    strip .both (left ++ body ++ right) = body := by
  rw [List.append_assoc]
  refine strip_iff.mpr ⟨body ++ right,padded_leading first (same_body has beginning),?_⟩
  rw [List.reverse_append]
  exact padded_leading last ending

end JsProof.Objects.Strings.Trimming
