import Test262NumericTextRules

/-!
Whitespace invariance over UTF-16 input. A numeral has a non-space at each end. The same check handles every accepted whitespace unit, without a sample cut-off on the code point.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralText
open Values


open NumericText (space trim)

def starts : Text → Bool
  | x::_ => !space x
  | [] => false

def clean (s : Text) := starts s && starts s.reverse

def pad (s : Text) (w : Nat) (front back : Bool) :=
  let u := if back then s ++ [w] else s
  if front then w :: u else u

variable {s : Text} {w : Nat}
theorem unchanged (ok : starts s = true) : s.dropWhile space = s := by
  cases s with
  | nil => cases ok
  | cons c cs =>
    rw [starts,Bool.not_eq_true'] at ok
    exact List.dropWhile_cons_of_neg (by rw [ok];decide)

theorem trimmed (ok : clean s = true) : trim s = s := by
  rw [clean,Bool.and_eq_true] at ok
  rw [trim,unchanged ok.1,unchanged ok.2,List.reverse_reverse]

theorem trailing (ok : clean s = true) (blank : space w = true) : trim (s ++ [w]) = s := by
  rw [clean,Bool.and_eq_true] at ok
  have start : starts (s ++ [w]) = true := by
    cases s with
    | nil => cases ok.1
    | cons => exact ok.1
  rw [trim,unchanged start,List.reverse_append]
  change ((w :: s.reverse).dropWhile space).reverse = s
  rw [List.dropWhile_cons_of_pos blank,unchanged ok.2,List.reverse_reverse]

theorem padding (ok : clean s = true) (blank : space w = true) (front back : Bool) :
    trim (pad s w front back) = s := by
  cases front with
  | false =>
    cases back
    · exact trimmed ok
    · exact trailing ok blank
  | true =>
    change trim (w :: (if back then s ++ [w] else s)) = s
    rw [trim,List.dropWhile_cons_of_pos blank]
    cases back
    · exact trimmed ok
    · exact trailing ok blank
end JsProof.Test262.IntlPluralText
