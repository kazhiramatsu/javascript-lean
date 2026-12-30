import ObjectRegExpDirection

/-! Store captures in source order, even inside backwards assertions.
Read a backreference in the current consumption order. Unset groups
match the empty string independently of matching direction. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace JsProof.Objects.RegExpDirections
open Values (Text)
open RegExpCore (Cursor Matcher Continue Forward Before Repeat)
open RegExpContext (Modes Mark consume consume_iff)


def record (d : Dir) (x : Cursor) (i : Nat) (y : Cursor) : Cursor :=
  {y with captures := (i,d.order (x.substring y)) :: y.captures}

theorem recorded (d : Dir) (x : Cursor) (i : Nat) (y : Cursor) :
    (record d x i y).slot i = some (d.order (x.substring y)) := by
  simp only [Cursor.slot,record,List.find?_cons,show (i == i) = true from Nat.beq_refl i,Option.map]

theorem suffix (hit : Before x y) (i : Nat) :
    x.rest.reverse = y.rest.reverse ++ ((record .backward x i y).slot i).getD [] := by
  have h := congrArg List.reverse hit.consumed.1
  rw [List.reverse_append] at h
  rw [recorded]
  exact h.symm

theorem same_position (d : Dir) (x : Cursor) (i : Nat) (y : Cursor) :
    Before y (record d x i y) := ⟨[],rfl,rfl⟩

def capture (d : Dir) (i : Nat) (m : Matcher) : Matcher := fun x k =>
  m x (fun y => k (record d x i y))

theorem captured (ok : Forward m) (d : Dir) (i : Nat) : Forward (capture d i m) := by
  constructor
  · intro x k z yes
    obtain ⟨y,hit,done⟩ := ok.success x (fun y => k (record d x i y)) z yes
    exact ⟨_,hit.trans (same_position d x i y),done⟩
  · intro x k t agree
    exact ok.congruent x (fun y => k (record d x i y)) (fun y => t (record d x i y))
      fun y hit => agree _ (hit.trans (same_position d x i y))

def reference (d : Dir) (fold : Bool) (i : Nat) : Matcher := fun x k =>
  (consume fold (d.order ((x.slot i).getD [])) x).bind k

theorem reverse_reference (fold : Bool) (i : Nat) :
    reference .backward fold i = RegExpBehind.reflected fold i := rfl

theorem unset {x : Cursor} (no : x.slot i = none) (d : Dir) (fold : Bool) (k : Continue) :
    reference d fold i x k = k x := by
  rw [reference,no]
  cases d <;> rfl

theorem referenced (d : Dir) (fold : Bool) (i : Nat) : Forward (reference d fold i) := by
  constructor
  · intro x k z ok
    obtain ⟨y,hit,done⟩ := Assign.bind_some_iff.mp ok
    exact ⟨y,(consume_iff.mp hit).effects.1,done⟩
  · intro x k t same
    rw [reference,reference]
    cases found : consume fold (d.order ((x.slot i).getD [])) x with
    | none => rfl
    | some y => exact same _ (consume_iff.mp found).effects.1

def anchor (s : Text) (d : Dir) (multi : Bool) (a : Mark) : Matcher := fun x k =>
  if a.accept s multi (align s d .forward x) then k x else none

theorem anchored (s : Text) (d : Dir) (multi : Bool) (a : Mark) :
    Forward (anchor s d multi a) := by
  constructor
  · intro x k z ok
    rw [anchor] at ok
    split at ok
    · exact ⟨x,.refl x,ok⟩
    · cases ok
  · intro x k t same
    rw [anchor,anchor,same _ (Before.refl x)]

end JsProof.Objects.RegExpDirections
