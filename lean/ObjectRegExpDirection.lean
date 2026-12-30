import ObjectRegExpBackward
import ObjectRegExpContextExec

/-! Matcher cursors are measured in the direction of consumption.
Both directions share one original subject. Re-enter any positive
or negative assertion at the original input boundary, preserving all
capture slots. Repeated direction changes do not lose information. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace JsProof.Objects.RegExpDirections
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Before Repeat)
open RegExpContext (Modes Mark consume consume_iff)


inductive Dir where
  | forward | backward
  deriving Repr, DecidableEq, Lean.ToExpr

def Dir.order : Dir → Text → Text
  | .forward => id
  | .backward => List.reverse

theorem Dir.length (d : Dir) (s : Text) : (d.order s).length = s.length := by
  cases d with
  | forward => rfl
  | backward => exact List.length_reverse

def Aligned (s : Text) (d : Dir) (x : Cursor) :=
  x.index ≤ s.length ∧ x.rest = (d.order s).drop x.index

theorem entered {s : Text} (small : i ≤ s.length) : Aligned s .forward (RegExpCore.initial i (s.drop i)) :=
  ⟨small,rfl⟩

theorem Aligned.after (start : Aligned s d x) (hit : Before x y) : Aligned s d y := by
  have total := hit.bounded.2
  rw [start.2,List.length_drop,Dir.length,Nat.add_sub_cancel' start.1] at total
  refine ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total),?_⟩
  obtain ⟨part,rest,idx⟩ := hit
  rw [idx,← List.drop_drop,← start.2,rest,List.drop_left]

def align (s : Text) (d goal : Dir) (x : Cursor) : Cursor :=
  if d = goal then x else
    let i := s.length-x.index
    ⟨i,(goal.order s).drop i,x.captures⟩

theorem aligned (ok : Aligned s d x) (goal : Dir) : Aligned s goal (align s d goal x) := by
  rw [align]
  split
  next yes => cases yes;exact ok
  next => exact ⟨Nat.sub_le _ _,rfl⟩

theorem slots (s : Text) (d goal : Dir) (x : Cursor) :
    (align s d goal x).captures = x.captures := by
  rw [align];split <;> rfl

theorem roundtrip (ok : Aligned s d x) (other : Dir) :
    align s other d (align s d other x) = x := by
  by_cases same : d = other
  · cases same; rw [align,ite_eq_left rfl,align,ite_eq_left rfl]
  · rw [align,ite_eq_right (Ne.symm same),align,ite_eq_right same]
    dsimp only
    rw [Nat.sub_sub_self ok.1,← ok.2]

theorem behind (s : Text) (x : Cursor) :
    (align s .forward .backward x).rest = (RegExpBehind.start s x).rest := by
  change s.reverse.drop (s.length-x.index) = (s.take x.index).reverse
  have h := congrArg List.reverse (List.take_append_drop x.index s).symm
  rw [List.reverse_append] at h
  have size : s.length-x.index = (s.drop x.index).reverse.length := by
    rw [List.length_reverse,List.length_drop]
  rw [h,size,List.drop_left]

end JsProof.Objects.RegExpDirections
