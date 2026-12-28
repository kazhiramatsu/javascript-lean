import Test262RegExpSpaceLoopMessage

/-! A finite set of positions decides the universal postcondition.
Check zero, every value supplied by the actual array and every value
in the specification enumeration. On the complement, both branches
are independent of the code unit. No iteration is enumerated by Lean
outside this set. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open Values (Text)
open RegExpSpaceTable (canonical present member exact_space Dense)

structure Loop where
  entries : List Nat
  stop : Nat
  firstSkip : Nat
  skip : Nat
  replacement : Text
  expected : Text
  yes : Text
  no : Text
  deriving Lean.ToExpr

def Loop.valid (p : Loop) :=
  RegExpSpaceTable.valid p.entries && decide (present 0 p.entries = false) &&
  decide (p.stop ≤ 65536 ∧ 0 < p.firstSkip ∧ p.firstSkip < 65536 ∧ 0 < p.skip ∧ p.skip < 65536) &&
  (plain p.replacement && Strings.allowed p.replacement) &&
  (safeText p.yes && safeText p.no) && Strings.allowed p.expected

structure Allowed (p : Loop) : Prop where
  dense : Dense p.entries
  absent : present 0 p.entries = false
  bounds : p.stop ≤ 65536 ∧ 0 < p.firstSkip ∧ p.firstSkip < 65536 ∧ 0 < p.skip ∧ p.skip < 65536
  simple : plain p.replacement = true
  replacement : Strings.allowed p.replacement = true
  yes : safeText p.yes = true
  no : safeText p.no = true
  expected : Strings.allowed p.expected = true

theorem admitted {p : Loop} (ok : p.valid = true) : Allowed p := by
  simp only [Loop.valid,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨dense,absent⟩,ranges⟩,⟨ok,valid⟩⟩,⟨yes,no⟩⟩,want⟩ := ok
  exact ⟨RegExpSpaceTable.dense dense,absent,ranges,ok,valid,yes,no,want⟩

def Active (p : Loop) (u : Nat) := u < p.stop ∧ u ≠ p.firstSkip ∧ u ≠ p.skip
def want (p : Loop) (u : Nat) := if present u p.entries then [u] else p.expected
def actual (p : Loop) (u : Nat) := answer true u p.replacement
def CorrectAt (p : Loop) (u : Nat) := Active p u → actual p u = want p u

def passes (p : Loop) (u : Nat) :=
  if u < p.stop ∧ u ≠ p.firstSkip ∧ u ≠ p.skip then decide (actual p u = want p u)
  else true

def samples (p : Loop) := 0 :: (p.entries ++ canonical)
def checkLoop (p : Loop) := (samples p).all (passes p)

theorem passes_iff : passes p u = true ↔ CorrectAt p u := by
  unfold passes CorrectAt Active
  split
  next yes => exact ⟨fun hit _ => of_decide_eq_true hit,fun h => decide_eq_true (h yes)⟩
  next no => exact ⟨fun _ h => False.elim (no h),fun _ => rfl⟩

theorem all_iff {f : Nat → Bool} {xs : List Nat} :
    xs.all f = true ↔ ∀ n ∈ xs, f n = true := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ n m
      cases m with
      | head => exact head
      | tail _ rest => exact tail n rest
    · exact fun h => ⟨h _ (.head _),fun n m => h _ (.tail _ m)⟩

theorem free (ok : Allowed p) (first : CorrectAt p 0)
    (outside : present u (p.entries ++ canonical) = false) : CorrectAt p u := by
  intro live
  have active : Active p 0 := ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) live.1,
    Nat.ne_of_lt ok.bounds.2.1,Nat.ne_of_lt ok.bounds.2.2.2.1⟩
  have agree := first active
  rw [want,ok.absent] at agree
  rw [RegExpSpaceTable.merge,exact_space] at outside
  obtain ⟨absent,clear⟩ := Bool.or_eq_false_iff.mp outside
  rw [actual,answer,RegExpSpaceClass.accepts,clear,want,absent]
  exact agree

theorem sufficient (ok : Allowed p) : checkLoop p = true ↔ ∀ u, CorrectAt p u := by
  unfold checkLoop
  rw [all_iff]
  constructor
  · intro all u
    cases known : present u (p.entries ++ canonical) with
    | true => exact passes_iff.mp (all u (.tail _ (member.mp known)))
    | false => exact free ok (passes_iff.mp (all _ (.head _))) known
  · exact fun h u _ => passes_iff.mpr (h u)

theorem failure (bad : checkLoop p = false) :
    ∃ u ∈ samples p, Active p u ∧ actual p u ≠ want p u := by
  unfold checkLoop at bad
  generalize samples p = xs at bad ⊢
  induction xs with
  | nil => cases bad
  | cons u xs ih =>
    rw [List.all_cons] at bad
    cases pass : passes p u with
    | false =>
      unfold passes at pass
      split at pass
      next active => exact ⟨u,.head _,active,of_decide_eq_false pass⟩
      next => cases pass
    | true =>
      rw [pass] at bad
      obtain ⟨n,m,wrong⟩ := ih bad
      exact ⟨n,.tail _ m,wrong⟩

end JsProof.Test262.RegExpSpaceLoop
