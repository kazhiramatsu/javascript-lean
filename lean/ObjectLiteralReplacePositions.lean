import ObjectLiteralReplaceScan
import ObjectRegExpAdvance

/-! Repeated global execution of the literal AST. Observe the stored
end index. On an empty match, advance by a single UTF-16 unit before
the next exec. The top LengthOfArrayLike value has a separate law. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)

def resume (s : Text) (a : Hit) : Nat :=
  if a.stop.index = a.start.index then RegExpExec.advance s a.stop.index false
  else a.stop.index

inductive Visits (s q : Text) : Nat → List Hit → Prop where
  | miss : (code q).Selected s (.ofNat start) none → Visits s q start []
  | matchAt : (code q).Selected s (.ofNat start) (some a) →
      Visits s q (resume s a) more → Visits s q start (a::more)

theorem resume_next (s q : Text) (i : Nat) :
    resume s (entry s q i) = next q i := by
  cases q with
  | nil =>
    change (if i = i then RegExpExec.advance s i false else i) = i+1
    rw [ite_eq_left rfl]
    rfl
  | cons u tail =>
    have pos : i < i + (u::tail).length := Nat.lt_add_of_pos_right (Nat.succ_pos _)
    change (if i + (u::tail).length = i then _ else i+(u::tail).length) = _
    rw [ite_eq_right (Nat.ne_of_gt pos),Replacement.next,
      Nat.max_eq_right (show 1 ≤ (u::tail).length from Nat.succ_le_succ (Nat.zero_le _))]

variable {s q : Text} {start i : Nat} {is : List Nat} {a b : List Hit}

theorem within_next (hit : At s q i) (room : s.length < ArraySearch.limit) :
    next q i ≤ ArraySearch.limit := by
  cases q with
  | nil => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Occurrence.bounded hit) room)
  | cons u tail =>
    rw [Replacement.next,Nat.max_eq_right (show 1 ≤ (u::tail).length from Nat.succ_le_succ (Nat.zero_le _))]
    exact Nat.le_trans hit.1 (Nat.le_of_lt room)

theorem visited_from (room : s.length < ArraySearch.limit)
    (steps : Matches s q .all start is) (small : start ≤ ArraySearch.limit) :
    Visits s q start (is.map (entry s q)) := by
  generalize m : Replacement.Mode.all = mode at steps
  induction steps with
  | done last => exact .miss (exhausted small last)
  | one _ => cases m
  | more first _ ih =>
    apply Visits.matchAt (selected small first)
    rw [resume_next]
    exact ih (within_next first.2.1 room) rfl

theorem unique (one : Visits s q start a) (two : Visits s q start b) : a = b := by
  induction one generalizing b with
  | miss stop =>
    cases two with
    | miss => rfl
    | matchAt other _ => cases ((RegExpCore.seek_iff.mpr stop).symm.trans
        (RegExpCore.seek_iff.mpr other))
  | matchAt first _ ih =>
    cases two with
    | miss other => cases ((RegExpCore.seek_iff.mpr first).symm.trans
        (RegExpCore.seek_iff.mpr other))
    | matchAt second tail =>
      have same := Option.some.inj ((RegExpCore.seek_iff.mpr first).symm.trans
        (RegExpCore.seek_iff.mpr second))
      cases same
      exact congrArg (List.cons _) (ih tail)

def trace (s q : Text) := (Replacement.positions .all s q).map (entry s q)

theorem trace_iff (room : s.length < ArraySearch.limit) :
    Visits s q 0 a ↔ a = trace s q := by
  have found := visited_from room (Replacement.correct .all s q) (Nat.zero_le _)
  exact ⟨fun h => unique h found,fun same => same.symm ▸ found⟩

theorem clamped (q : Text) :
    (code q).start (.ofNat (ArraySearch.limit+1)) = ArraySearch.limit := by
  change ArraySearch.toLength (ArraySearch.truncate (.ofNat (ArraySearch.limit+1))) = _
  rw [ArraySearch.trunc_nat (by decide),ArraySearch.toLength,Nat.min_eq_right (Nat.le_succ _)]

theorem at_limit (extreme : s.length = ArraySearch.limit) :
    ∃ h, (code []).Selected s (.ofNat (s.length+1)) (some h) ∧
      resume s h = s.length+1 := by
  refine ⟨entry s [] s.length,?_,resume_next ..⟩
  unfold RegExpCore.Code.Selected
  rw [extreme,clamped]
  dsimp only
  rw [ite_eq_left (Nat.le_refl _)]
  rw [← extreme]
  exact .found (hit (Occurrence.empty.mpr (Nat.le_refl _)))

theorem repeatable (extreme : s.length = ArraySearch.limit) (bound : start ≤ s.length+1) :
    ∃ h, (code []).Selected s (.ofNat start) (some h) ∧
      resume s h ≤ s.length+1 := by
  cases Nat.lt_or_ge start (s.length+1) with
  | inl lt =>
    have inside := Nat.le_of_lt_succ lt
    have needle : First s [] start start :=
      ⟨Nat.le_refl _,Occurrence.empty.mpr inside,
        fun _ lo less => False.elim (Nat.not_le_of_gt less lo)⟩
    refine ⟨entry s [] start,selected (extreme ▸ inside) needle,?_⟩
    rw [resume_next]
    exact Nat.succ_le_succ inside
  | inr ge =>
    have eq := Nat.le_antisymm bound ge
    subst start
    obtain ⟨a,step,again⟩ := at_limit extreme
    exact ⟨a,step,Nat.le_of_eq again⟩

theorem no_completion (extreme : s.length = ArraySearch.limit)
    (bound : start ≤ s.length+1) : ¬ Visits s [] start a := by
  intro run
  induction run with
  | miss step =>
    obtain ⟨_,next,_⟩ := repeatable extreme bound
    cases ((RegExpCore.seek_iff.mpr step).symm.trans (RegExpCore.seek_iff.mpr next))
  | matchAt step _ ih =>
    obtain ⟨_,next,le⟩ := repeatable extreme bound
    have eq := Option.some.inj ((RegExpCore.seek_iff.mpr step).symm.trans
      (RegExpCore.seek_iff.mpr next))
    cases eq
    exact ih le

end JsProof.Objects.LiteralReplace
