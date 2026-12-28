import ObjectRegExpEscape

/-! Every escaped string is valid UTF-16 and has no isolated
surrogate. Input validity is only the 16-bit code-unit bound. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpEscape
open Values (Text)
open Strings.Unicode (Surrogate Formed valid_cons wellFormed_iff)
open Strings.Iteration (split)
open RegExpUnicode (points)

structure Clean (s : Text) : Prop where
  valid : Text.Valid s
  formed : Formed s

theorem Clean.head (ok : Clean s) (small : u < 65536) (no : ¬Surrogate u) : Clean (u :: s) :=
  ⟨valid_cons.mpr ⟨small,ok.valid⟩,.plain no ok.formed⟩

theorem Clean.ascii (ok : Clean s) (small : u < 128) : Clean (u :: s) :=
  ok.head (Nat.lt_trans small (by decide))
    (fun h => Nat.not_le_of_gt (Nat.lt_trans small (by decide)) h.1)

theorem Clean.pair (ok : Clean s) (both : Text.SurrogatePair u v) : Clean (u :: v :: s) :=
  ⟨valid_cons.mpr ⟨Nat.lt_trans both.2.1 (by decide),
    valid_cons.mpr ⟨Nat.lt_trans both.2.2.2 (by decide),ok.valid⟩⟩,.pair both ok.formed⟩

theorem Clean.digit (ok : Clean s) (bound : u < 16) : Clean (hex u :: s) :=
  ok.ascii (Nat.lt_trans (hex_bound bound) (by decide))

theorem Clean.short (ok : Clean s) (bound : u < 256) : Clean (byte u ++ s) :=
  (ok.digit (Nat.mod_lt u (by decide : 0 < 16))).digit
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mpr bound)

theorem Clean.long (ok : Clean s) (bound : u < 65536) : Clean (word u ++ s) := by
  rw [word,List.append_assoc]
  exact (ok.short (Nat.mod_lt u (by decide : 0 < 256))).short
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr bound)

theorem control_ascii (ok : controls u = some x) : x < 128 := by
  unfold controls at ok
  split at ok <;> cases ok <;> decide

theorem Clean.control (ok : Clean s) (bound : u < 65536) (no : ¬Surrogate u) :
    Clean (control u ++ s) := by
  rw [RegExpEscape.control]
  cases h : controls u with
  | some x => exact (ok.ascii (control_ascii h)).ascii (by decide)
  | none =>
    dsimp only
    split
    next =>
      split
      next yes => exact ((ok.short yes).ascii (by decide)).ascii (by decide)
      next => exact ((ok.long bound).ascii (by decide)).ascii (by decide)
    next => exact ok.head bound no

theorem alnum_small (yes : alnum u = true) : u < 256 := by
  rcases of_decide_eq_true yes with n | upper | lower
  · exact Nat.lt_of_le_of_lt n.2 (by decide)
  · exact Nat.lt_of_le_of_lt upper.2 (by decide)
  · exact Nat.lt_of_le_of_lt lower.2 (by decide)

theorem Clean.single (ok : Clean s) (bound : u < 65536) (first : Bool) :
    Clean (emit first u ++ s) := by
  rw [emit,ite_eq_right (Nat.not_le_of_gt bound)]
  split
  next => exact ((ok.long bound).ascii (by decide)).ascii (by decide)
  next no =>
    split
    next h => exact ((ok.short (alnum_small (Bool.and_eq_true_iff.mp h).2)).ascii
      (by decide)).ascii (by decide)
    next =>
      split
      next => exact (ok.head bound no).ascii (by decide)
      next => exact ok.control bound no

theorem clean_build (valid : Text.Valid s) (first : Bool) :
    Clean (build first (points (split s))) := by
  have empty : Clean [] := ⟨(fun _ member => nomatch member),.empty⟩
  induction s using split.induct generalizing first with
  | case1 => exact empty
  | case2 u => exact empty.single (Text.valid_singleton.mp valid) first
  | case3 u v tail yes ih =>
    rw [no_split yes]
    exact (ih (fun _ h => valid _ (.tail _ (.tail _ h))) false).pair yes
  | case4 u v tail no ih =>
    rw [split,ite_eq_right no]
    exact (ih (fun _ h => valid _ (.tail _ h)) false).single (valid u (.head _)) first

theorem well_formed (valid : Text.Valid s) :
    Text.Valid (escape s) ∧ Strings.Unicode.wellFormed (escape s) = true :=
  ⟨(clean_build valid true).valid,wellFormed_iff.mpr (clean_build valid true).formed⟩

end JsProof.Objects.RegExpEscape
