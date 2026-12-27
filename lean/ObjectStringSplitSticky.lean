import ObjectStringSplitPattern

/-! RegExp.prototype[Symbol.split] on fresh local matchers with
the sticky flag. The accumulator is the interval from p to q. For
an empty matcher a pending unit models advancing past the zero-width
match at p before accepting the next boundary. No captures are present. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Sticky
open Values (Text)

inductive Cuts (r : Rule) : Text → Text → Nat → List Text → Prop where
  | full : Cuts r pending s 0 []
  | endText : Cuts r pending [] (n+1) [pending]
  | miss : r.atom.accepts c = false → Cuts r (pending ++ [c]) rest (n+1) out →
      Cuts r pending (c :: rest) (n+1) out
  | found : Matched r (c :: rest) tail → Cuts r [] tail n out →
      Cuts r pending (c :: rest) (n+1) (pending :: out)

def scan (r : Rule) (pending s : Text) (limit : Nat) : Nat → List Text
  | 0 => if limit = 0 then [] else [pending]
  | fuel+1 => match limit,s with
    | 0,_ => []
    | _+1,[] => [pending]
    | n+1,c :: rest =>
      if r.atom.accepts c then pending :: scan r [] (skip r rest) n fuel
      else scan r (pending ++ [c]) rest (n+1) fuel

def units (s : Text) (limit : Nat) := (s.take limit).map fun c => [c]

inductive Gaps : Option Nat → Text → Nat → List Text → Prop where
  | full : Gaps prev s 0 []
  | empty : Gaps none [] (n+1) []
  | last : Gaps (some c) [] (n+1) [[c]]
  | advance : Gaps (some c) rest (n+1) out → Gaps none (c :: rest) (n+1) out
  | take : Gaps (some c) rest n out → Gaps (some p) (c :: rest) (n+1) ([p] :: out)

def split (s : Text) (p : Pattern) (n : Nat) : List Text :=
  match p with
  | .empty => units s n
  | .rule r => scan r [] s n s.length

def Split (s : Text) (p : Pattern) (n : Nat) (out : List Text) :=
  match p with
  | .empty => Gaps none s n out
  | .rule r => Cuts r [] s n out

variable {s pending : Text} {fuel n : Nat} {r : Rule} {out : List Text}

theorem scanned (r : Rule) (pending : Text) (n : Nat) (room : s.length ≤ fuel) :
    Cuts r pending s n (scan r pending s n fuel) := by
  induction fuel generalizing s pending n with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero room)
    cases eq
    cases n with
    | zero => exact .full
    | succ => exact .endText
  | succ k ih =>
    cases n with
    | zero => exact .full
    | succ n =>
      cases s with
      | nil => exact .endText
      | cons c rest =>
        have bound := Nat.le_of_succ_le_succ room
        rw [scan]
        split
        next yes =>
          have yes' := matched (r:=r) yes rest
          exact .found yes' (ih _ _ (Nat.le_trans yes'.exact.2.2 bound))
        next no => exact .miss (Bool.eq_false_iff.mpr no) (ih _ _ bound)

theorem Cuts.exact (proof : Cuts r pending s n out) (room : s.length ≤ fuel) :
    scan r pending s n fuel = out := by
  induction proof generalizing fuel with
  | full | endText => cases fuel <;> rfl
  | miss no _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ room)
    | succ k =>
      rw [scan]
      rw [no]
      exact ih (Nat.le_of_succ_le_succ room)
  | found yes _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ room)
    | succ k =>
      obtain ⟨ok,eq,bound⟩ := yes.exact
      rw [scan]
      rw [ok,eq,ih (Nat.le_trans bound (Nat.le_of_succ_le_succ room))]
      rfl

theorem pending_gaps (c : Nat) (s : Text) (n : Nat) :
    Gaps (some c) s n (units (c :: s) n) := by
  induction s generalizing c n with
  | nil =>
    cases n with
    | zero => exact .full
    | succ k => cases k <;> exact .last
  | cons x s ih =>
    cases n with
    | zero => exact .full
    | succ k => exact .take (ih x k)

theorem gaps (s : Text) (n : Nat) : Gaps none s n (units s n) := by
  cases n with
  | zero => exact .full
  | succ k =>
    cases s with
    | nil => exact .empty
    | cons c rest => exact .advance (pending_gaps c rest (k+1))

theorem Gaps.exact (proof : Gaps prev s n out) : units (prev.toList ++ s) n = out := by
  induction proof with
  | full | empty => rfl
  | @last c n => cases n <;> rfl
  | advance _ ih => exact ih
  | take _ ih => exact congrArg (List.cons _) ih

theorem split_iff : split s p n = out ↔ Split s p n out := by
  cases p with
  | empty =>
    exact ⟨fun eq => eq ▸ gaps ..,fun proof => Gaps.exact proof⟩
  | rule r =>
    exact ⟨fun eq => eq ▸ scanned r [] n (Nat.le_refl _),fun proof =>
      Cuts.exact proof (Nat.le_refl _)⟩

end JsProof.Objects.Strings.Sticky
