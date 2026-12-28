import ObjectRegExpSplitLoop

/-! ECMA-262 (2025) §22.2.6.14 steps 14–18. The zero limit exits
before every possible execution. An empty subject leads to a single
RegExpExec without first writing the trial index, and reads no result
fields. A miss in that branch adds the empty string. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpExec (Ops)
open Outcome (after Follows)

def emptyValue := Value.primitive (.text [])

variable {S : Type} {ops : Ops S} {q : Request} {h : Heap S}

def finishEmpty (q : Request) : Option ObjectId → Heap S → Option (Outcome S Value)
  | some _,h => some (.normal (.object q.array),h)
  | none,h =>
    (append h q.array 0 emptyValue).map fun t => (.normal (.object q.array),t)

def FinishedEmpty (q : Request) : Option ObjectId → Heap S → Outcome S Value → Prop
  | some _,h,out => (.normal (.object q.array),h) = out
  | none,h,out => ∃ t, Appended h q.array 0 emptyValue t ∧ out = (.normal (.object q.array),t)

theorem finishEmpty_iff :
    finishEmpty q hit h = some out ↔ FinishedEmpty q hit h out := by
  cases hit with
  | some => exact ⟨Option.some.inj,congrArg some⟩
  | none =>
    rw [finishEmpty,FinishedEmpty]
    constructor
    · intro ok
      cases push : append h q.array 0 emptyValue with
      | none => rw [push] at ok;cases ok
      | some u => rw [push] at ok;cases ok;exact ⟨u,append_iff.mp push,rfl⟩
    · rintro ⟨t,push,rfl⟩
      rw [append_iff.mpr push];rfl

def start (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S) :=
  if q.limit = 0 then some (.normal (.object q.array),h)
  else if q.subject = [] then after (RegExpExec.run ops h q.splitter []) (finishEmpty q)
  else scan ops q fuel h

def Started (ops : Ops S) (q : Request) (fuel : Nat) (h : Heap S) (out : Outcome S Value) :=
  if q.limit = 0 then (.normal (.object q.array),h) = out
  else if q.subject = [] then Follows (RegExpExec.Executes ops h q.splitter []) (FinishedEmpty q) out
  else Scanned ops q fuel h out

theorem start_iff : start ops q fuel h = some out ↔ Started ops q fuel h out := by
  rw [start,Started]
  split
  · exact ⟨Option.some.inj,congrArg some⟩
  · split
    · exact Outcome.after_iff (fun _ => RegExpExec.run_iff) fun _ _ => finishEmpty_iff
    · exact scan_iff

theorem zero (noRoom : q.limit = 0) (ops : Ops S) (fuel : Nat) (h : Heap S) :
    start ops q fuel h = some (.normal (.object q.array),h) := by
  rw [start,ite_eq_left noRoom]

theorem empty_hit (room : q.limit ≠ 0) (empty : q.subject = [])
    (hit : RegExpExec.Executes ops h q.splitter [] (.normal (some i),t)) (fuel : Nat) :
    start ops q fuel h = some (.normal (.object q.array),t) := by
  apply start_iff.mpr
  rw [Started,ite_eq_right room,ite_eq_left empty]
  exact .normal hit rfl

theorem empty_miss (room : q.limit ≠ 0) (empty : q.subject = [])
    (miss : RegExpExec.Executes ops h q.splitter [] (.normal none,t))
    (pushed : Appended t q.array 0 emptyValue u) (fuel : Nat) :
    start ops q fuel h = some (.normal (.object q.array),u) := by
  apply start_iff.mpr
  rw [Started,ite_eq_right room,ite_eq_left empty]
  exact .normal miss ⟨u,pushed,rfl⟩

theorem unique_start (left : Started ops q m h a) (right : Started ops q n h b) : a = b := by
  by_cases noRoom : q.limit = 0
  · have fixed : start ops q m h = start ops q n h := by rw [zero noRoom,zero noRoom]
    exact Option.some.inj ((start_iff.mpr left).symm.trans (fixed.trans (start_iff.mpr right)))
  by_cases empty : q.subject = []
  · have fixed : start ops q m h = start ops q n h := by
      rw [start,start,ite_eq_right noRoom,ite_eq_right noRoom,ite_eq_left empty,ite_eq_left empty]
    exact Option.some.inj ((start_iff.mpr left).symm.trans (fixed.trans (start_iff.mpr right)))
  rw [Started,ite_eq_right noRoom,ite_eq_right empty] at left right
  exact unique left right

end JsProof.Objects.RegExpSplit
