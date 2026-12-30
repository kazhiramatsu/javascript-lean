import ObjectIntlRoundPattern

/-!
testNumberFormat.buildExpected. Detect the leading ASCII minus, split at
the first period, replace ASCII digits and use the selected calibration
captures. Neither the decimal separator nor a minus sign is hard-coded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Values (Text)

def letters (a : Alphabet) (s : Text) :=
  s.map (fun u => if digit u then a.glyph u else u)

theorem spell {s : Text} (valid : DigitsOf s) (a : Alphabet) : letters a s = a.localize s := by
  induction s with
  | nil => rfl
  | cons d ds ih =>
    have isDigit : digit d = true := decide_eq_true (valid _ (.head ..))
    have tail := ih (fun _ h => valid _ (.tail _ h))
    unfold letters Alphabet.localize at *
    rw [List.map_cons,List.map_cons,tail,isDigit]; rfl

def notPeriod (k : Nat) := decide (k ≠ 46)

theorem splitAtPoint {b : Body} (valid : b.WellFormed) :
    span notPeriod b.code = (b.whole,point b.fraction) := by
  apply greedy
  · intro k h
    exact decide_eq_true (Nat.ne_of_gt
      (Nat.lt_of_lt_of_le (by decide : 46 < 48) (valid.2.1 _ h).1))
  · cases b.fraction <;> first | exact True.intro | rfl

theorem signedInput {b : Body} (valid : b.WellFormed) (negative : Bool) :
    sign (signed negative b.code) = (negative,b.code) := by
  cases negative with
  | true => rfl
  | false =>
    have left := valid.1
    have all := valid.2.1
    unfold Body.code
    cases eq : b.whole with
    | nil => exact (left eq).elim
    | cons d ds =>
      rw [eq] at all
      obtain ⟨n,digit⟩ := Nat.exists_eq_add_of_le (all d (.head ..)).1
      rw [digit,Nat.add_comm 48 n]
      rfl

def build (a : Alphabet) (f : Bool → Affix) (raw : Text) : Text :=
  let (neg,s) := sign raw
  let parts := f neg
  let (l,t) := span notPeriod s
  let suffixText := match t with
    | [] => parts.right
    | _::r => parts.separator ++ (letters a r ++ parts.right)
  parts.left ++ (letters a l ++ suffixText)

theorem agreement {b : Body} (valid : b.WellFormed) (negative : Bool)
    (a : Alphabet) (f : Bool → Affix) :
    build a f (signed negative b.code) = localized a (f negative) b := by
  unfold build localized
  rw [signedInput valid]
  dsimp only
  rw [splitAtPoint valid]
  dsimp only
  rw [spell valid.2.1 a]
  have all := valid.2.2
  cases eq : b.fraction with
  | nil => rfl
  | cons d ds =>
    rw [eq] at all
    have hit := spell all a
    rw [ite_eq_right (by exact fun h => nomatch h)]
    change _ ++ (_ ++ (_ ++ (letters a (d::ds) ++ _))) = _
    rw [hit]

end JsProof.Objects.Intl.Round
