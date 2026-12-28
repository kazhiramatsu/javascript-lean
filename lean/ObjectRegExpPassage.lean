import ObjectRegExpPassageRepeat

/-! All non-sticky global attempts, including intermediate misses
and the final attempt at end-of-input. Only positive-width hits
advance this counting loop. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPassage
open Values (Text)
open RegExpCore (Code Hit Cursor Scanned initial)

inductive Walk (p : Code) : Nat → Text → Nat → Prop where
  | done : p.attempt i [] = none → Walk p i [] 0
  | miss : p.attempt i (u :: s) = none → Walk p (i+1) s n → Walk p i (u :: s) n
  | found : p.attempt i (u :: s) = some x → i < x.index →
      Walk p x.index x.rest n → Walk p i (u :: s) (n+1)

inductive Step (p : Code) (i : Nat) (s : Text) : Nat → Prop where
  | done : Scanned p i s none → Step p i s 0
  | next : Scanned p i s (some a) → i < a.stop.index →
      Walk p a.stop.index a.stop.rest n → Step p i s (n+1)

variable {p : Code} {s : Text} {n i : Nat}

theorem Walk.first (ok : Walk p i s n) (free : p.sticky = false) : Step p i s n := by
  induction ok with
  | done endAt => exact .done (.exhausted endAt)
  | miss fail _ ih =>
    cases ih with
    | done last => exact .done (.retry fail free last)
    | next hit less more => exact .next (.retry fail free hit) (Nat.lt_trans (Nat.lt_succ_self _) less) more
  | found hit less more => exact .next (.found hit) less more

theorem Walk.bound (ok : Walk p i s n) : n ≤ s.length := by
  induction ok with
  | done => exact Nat.le_refl _
  | miss _ _ ih => exact Nat.le_succ_of_le ih
  | found hit less _ ih =>
    have before := RegExpCore.matched hit
    have shorter := before.shorter (Nat.ne_of_gt less)
    exact Nat.lt_iff_add_one_le.mp (Nat.lt_of_le_of_lt ih shorter)

end JsProof.Objects.RegExpPassage
