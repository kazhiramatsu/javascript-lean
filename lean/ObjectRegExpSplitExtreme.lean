import ObjectRegExpSplitClamp

/-! ECMA-262 (2025) §22.2.6.14. A successful first exec may
report a cursor at or beyond the end. Record the strict assignment,
the dynamic call and both number reads with their successive heaps,
then derive the full scan for every fuel budget of at least two. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpExec (lastKey)
open ArraySearch (truncate toLength)
variable {S : Type} {a : RegExpExec.Ops S} {q : Request} {h r : Heap S}

def edge (a : RegExpExec.Ops S) (q : Request) (h : Heap S) : Option (Heap S) := do
  if 0 < q.subject.length ∧ 1 < q.limit then
    let (.normal (),t) ← RegExpQuery.strictWrite a h q.splitter (cursorValue zeroCursor) | none
    let (.normal (some i),u) ← RegExpExec.run a t q.splitter q.subject | none
    let (.normal n,v) ← RegExpReplace.number a u q.splitter lastKey | none
    if q.subject.length ≤ toLength (truncate n) then
      let w ← append v q.array 0 emptyValue
      let (.normal size,z) ← RegExpReplace.number a w i Assign.lengthKey | none
      if toLength (truncate size) ≤ 1 then append z q.array 1 emptyValue else none
    else none
  else none

def Edge (a : RegExpExec.Ops S) (q : Request) (h r : Heap S) :=
  0 < q.subject.length ∧ 1 < q.limit ∧ ∃ t i u n v w size z,
    RegExpQuery.Written a h q.splitter (cursorValue zeroCursor) (.normal (),t) ∧
    RegExpExec.Executes a t q.splitter q.subject (.normal (some i),u) ∧
    RegExpReplace.NumberRead a u q.splitter lastKey (.normal n,v) ∧
    q.subject.length ≤ toLength (truncate n) ∧ stopAt q n = q.subject.length ∧
    Appended v q.array 0 emptyValue w ∧
    RegExpReplace.NumberRead a w i Assign.lengthKey (.normal size,z) ∧
    toLength (truncate size) ≤ 1 ∧ Appended z q.array 1 emptyValue r

theorem unrolled (ok : edge a q h = some r) : Edge a q h r := by
  unfold edge at ok
  split at ok
  case isFalse => cases ok
  rename_i pre
  obtain ⟨_,set,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  obtain ⟨_,ran,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  obtain ⟨_,read,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  split at ok
  case isFalse => cases ok
  rename_i high
  obtain ⟨_,push,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,length,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  rotate_left
  · cases ok
  split at ok
  next small =>
    exact ⟨pre.1,pre.2,_,_,_,_,_,_,_,_,RegExpQuery.strict_iff.mp set,
      RegExpExec.run_iff.mp ran,RegExpReplace.number_iff.mp read,high,overshoot high,
      append_iff.mp push,RegExpReplace.number_iff.mp length,small,append_iff.mp ok⟩
  next => cases ok

theorem Edge.starts (ok : Edge a q h r) (fuel : Nat) :
    Started a q (fuel+2) h (.normal (.object q.array),r) := by
  obtain ⟨subject,space,_,_,_,_,_,_,_,_,set,ran,read,high,_,push,len,small,last⟩ := ok
  have first := clamped_first subject space set ran read high push len small
  have nonempty : q.subject ≠ [] := by
    intro eq
    rw [eq] at subject
    exact Nat.not_lt_zero _ subject
  rw [Started,ite_eq_right (Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) space)),
    ite_eq_right nonempty]
  exact scan_iff.mp (clamped_result fuel subject first last)

end JsProof.Objects.RegExpSplit
