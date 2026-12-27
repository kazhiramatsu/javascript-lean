import Test262Update

/-!
Every String containing the letter u (U+0075) fails StringNumericLiteral.
This handles all source layouts with a function token, including native
representations with comments or surrounding whitespace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Native
open NumericText

theorem trimmed_front {s : Text} (m : 117 ∈ s) : 117 ∈ s.dropWhile space := by
  induction m with
  | head => exact .head _
  | tail x _ ih =>
    rw [List.dropWhile_cons]
    cases space x
    · exact .tail _ (by assumption)
    · exact ih

theorem trimmed {s : Text} (m : 117 ∈ s) : 117 ∈ trim s := by
  exact List.mem_reverse.mpr (trimmed_front (List.mem_reverse.mpr (trimmed_front m)))

theorem scanned {s : Text} (m : 117 ∈ s) (base value count : Nat) :
    117 ∈ (scan base value count s).rest := by
  induction m generalizing value count with
  | head =>
    have bad : NumericText.digit base 117 = none := by
      change (if base < base then some base else none) = _
      exact ite_eq_right (Nat.lt_irrefl _)
    rw [scan,bad]
    exact .head _
  | tail x old ih =>
    rw [scan]
    cases NumericText.digit base x with
    | none => exact .tail x old
    | some => exact ih _ _

theorem signed {s : Text} (m : 117 ∈ s) : 117 ∈ (sign s).2 := by
  cases m with
  | head => exact .head _
  | tail x old =>
    iterate 46
      cases x
      · first | exact old | exact .tail _ old
      rename_i x
    exact .tail _ old

theorem nonempty {s : Text} (m : 117 ∈ s) : s.isEmpty = false := by
  cases m <;> rfl

theorem invalid_integer {s : Text} (m : 117 ∈ s) (base : Nat) : integer base s = none := by
  unfold integer
  dsimp only
  rw [nonempty (scanned m base 0 0),Bool.and_false]
  rfl

theorem invalid_power {s : Text} (m : 117 ∈ s) : power s = none := by
  unfold power
  split
  · cases m
  · cases m with | tail _ old =>
      dsimp only
      rw [nonempty (scanned (signed old) 10 0 0),Bool.and_false]
      rfl
  · cases m with | tail _ old =>
      dsimp only
      rw [nonempty (scanned (signed old) 10 0 0),Bool.and_false]
      rfl
  · rfl

theorem same_text {x y : Text} (eq : (x == y) = true) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> first | rfl | cases eq
  | cons n xs ih =>
    cases y with
    | nil => cases eq
    | cons k ys =>
      change List.beq (n::xs) (k::ys) = true at eq
      rw [List.beq_cons_cons,Bool.and_eq_true] at eq
      rw [Nat.eq_of_beq_eq_true eq.1,ih eq.2]

theorem different {s : Text} (m : 117 ∈ s) :
    (s == [73,110,102,105,110,105,116,121]) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have eq := same_text yes
  rw [eq] at m
  repeat (cases m; rename_i m)
  cases m

-- Pattern splitting over imported sparse Nat literals uses choice. These
-- short fixed enumerations reduce the ASCII prefix using Nat.casesOn.
def fraction (v : Digits) : Digits :=
  match v.rest with
  | 46 :: after => scan 10 v.value 0 after
  | rest => Digits.mk v.value 0 rest

theorem fraction_mem (v : Digits) (m : 117 ∈ v.rest) : 117 ∈ (fraction v).rest := by
  obtain ⟨n,c,rest⟩ := v
  change 117 ∈ rest at m
  cases m with
  | head => exact .head _
  | tail x old =>
    iterate 46
      cases x
      · exact .tail _ old
      rename_i x
    cases x
    · exact scanned old 10 n 0
    · exact .tail _ old

def finish (neg : Bool) (count : Nat) (tail : Digits) : Option NumericText.Literal := do
  guard (count + tail.count > 0)
  let e ← power tail.rest
  let r := reduce tail.value (count + tail.count)
  return .decimal neg r.1 (e - (tail.count : Int) + r.2)

theorem bad_finish {tail : Digits} (m : 117 ∈ tail.rest) (neg count) :
    finish neg count tail = none := by
  unfold finish
  by_cases test : count + tail.count > 0
  · have g : (guard (count + tail.count > 0) : Option Unit) = some () := by
      unfold guard; rw [ite_eq_left test]; rfl
    rw [g]
    change (power tail.rest >>= fun e =>
      let r := reduce tail.value (count + tail.count)
      some (.decimal neg r.1 (e - (tail.count : Int) + r.2))) = (none : Option NumericText.Literal)
    rw [invalid_power m]; rfl
  · have g : (guard (count + tail.count > 0) : Option Unit) = none := by
      unfold guard; rw [ite_eq_right test]; rfl
    rw [g]; rfl

theorem invalid_decimal {s : Text} (m : 117 ∈ s) : decimal s = none := by
  have body := signed m
  have whole := scanned body 10 0 0
  unfold decimal
  dsimp only
  rw [different body,ite_eq_right (by decide : ¬ false = true)]
  exact bad_finish (fraction_mem _ whole) (sign s).1 (scan 10 0 0 (sign s).2).count

set_option maxHeartbeats 2400000 in
theorem invalid_zero {s : Text} (m : 117 ∈ 48::s) : parse (48::s) = none := by
  cases s with
  | nil => exact invalid_decimal m
  | cons x xs =>
    iterate 121
      cases x
      · first | exact invalid_decimal m | (cases m; rename_i h; cases h; apply invalid_integer; assumption)
      rename_i x
    exact invalid_decimal m

theorem invalid {s : Text} (m : 117 ∈ s) : parse s = none := by
  cases s with
  | nil => cases m
  | cons n rest =>
    iterate 48
      cases n
      · exact invalid_decimal m
      rename_i n
    cases n
    · exact invalid_zero m
    · exact invalid_decimal m

theorem malformed {s : Text} (m : 117 ∈ s) :
    NumericText.evaluate (parse (trim s)) = some .nan := by
  rw [invalid (trimmed m)]; rfl

theorem keyword (before after : Text) :
    117 ∈ before ++ GeneratorMeta.ascii "function" ++ after := by
  rw [List.append_assoc]
  induction before with
  | nil => exact .tail _ (.head _)
  | cons _ _ ih => exact .tail _ ih

end Native
end JsProof.Test262.UpdateEnv
