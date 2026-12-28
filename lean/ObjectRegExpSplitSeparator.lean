import ObjectRegExpSplitCopies

/-! ECMA-262 (2025) §22.2.6.14 step 19.d.iv. The separator first
commits the pending substring. Filling the result array at this point
skips even the length read. Otherwise only the captures up to the
remaining limit are read. Exceeding the evaluator's independent
capture budget returns no certificate. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open Values (Text Number)
open RegExpExec (Ops)
open RegExpReplace (number NumberRead number_iff)
open Outcome (after Follows)
open ArraySearch (truncate toLength)

variable {S : Type} {ops : Ops S} {q : Request} {h : Heap S} {i e n : Nat} {x : Cursor}

def needed (q : Request) (n : Nat) (len : Number) :=
  min (toLength (truncate len) - 1) (q.limit-n)

theorem needed_bounded (room : n ≤ q.limit) (len : Number) :
    n + needed q n len ≤ q.limit :=
  Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) n) (Nat.le_of_eq (Nat.add_sub_of_le room))

def gathers (ops : Ops S) (q : Request) (i e n : Nat) (len : Number) (h : Heap S) :=
  let k := needed q n len
  if k ≤ q.capacity then copy ops q i e k 1 n h else none

def Gathered (ops : Ops S) (q : Request) (i e n : Nat) (len : Number) (h : Heap S)
    (out : Reply S) :=
  needed q n len ≤ q.capacity ∧ Copied ops q i e (needed q n len) 1 n h out

theorem gathers_iff : gathers ops q i e n len h = some out ↔ Gathered ops q i e n len h out := by
  unfold gathers Gathered
  dsimp only
  split
  next yes => rw [and_iff_right yes,copy_iff]
  next no => exact ⟨(by intro hit; cases hit),fun hit => False.elim (no hit.1)⟩

def more (ops : Ops S) (q : Request) (i e n : Nat) (h : Heap S) :=
  if n = q.limit then some (.normal none,h)
  else after (number ops h i Assign.lengthKey) (gathers ops q i e n)

def More (ops : Ops S) (q : Request) (i e n : Nat) (h : Heap S) (out : Reply S) :=
  if n = q.limit then (.normal none,h) = out
  else Follows (NumberRead ops h i Assign.lengthKey) (Gathered ops q i e n) out

theorem more_iff : more ops q i e n h = some out ↔ More ops q i e n h out := by
  rw [more,More]
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · exact Outcome.after_iff (fun _ => number_iff) fun _ _ => gathers_iff

def gap (q : Request) (x : Cursor) :=
  Value.primitive (.text ((q.subject.drop x.prev).take (x.index-x.prev)))

def separator (ops : Ops S) (q : Request) (x : Cursor) (i e : Nat) (h : Heap S) :=
  (append h q.array x.count (gap q x)).bind (more ops q i e (x.count+1))

def Separator (ops : Ops S) (q : Request) (x : Cursor) (i e : Nat) (h : Heap S) (out : Reply S) :=
  ∃ t, Appended h q.array x.count (gap q x) t ∧ More ops q i e (x.count+1) t out

theorem separator_iff :
    separator ops q x i e h = some out ↔ Separator ops q x i e h out := by
  constructor
  · intro ok
    obtain ⟨t,push,tail⟩ := Assign.bind_some_iff.mp ok
    exact ⟨t,append_iff.mp push,more_iff.mp tail⟩
  · rintro ⟨t,push,tail⟩
    rw [separator,append_iff.mpr push]
    exact more_iff.mpr tail

theorem limit_reached (push : Appended h q.array x.count (gap q x) t)
    (stop : x.count+1 = q.limit) (ops : Ops S) (i e : Nat) :
    separator ops q x i e h = some (.normal none,t) :=
  separator_iff.mpr ⟨t,push,by rw [More,ite_eq_left stop]⟩

theorem length_failed (push : Appended h q.array x.count (gap q x) t)
    (go : x.count+1 ≠ q.limit)
    (failed : NumberRead ops t i Assign.lengthKey (.throwValue error,u)) (e : Nat) :
    separator ops q x i e h = some (.throwValue error,u) :=
  separator_iff.mpr ⟨t,push,by rw [More,ite_eq_right go];exact .thrown failed⟩

end JsProof.Objects.RegExpSplit
