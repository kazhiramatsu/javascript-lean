import ObjectRegExpSplit

/-! ECMA-262 (2025) §22.2.6.14 step 19. An exec override can
write a lastIndex beyond the input. A successful first match with
no captures then contributes one empty gap and an empty suffix,
regardless of the amount by which lastIndex overshoots. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open Values (Number Text)
open ArraySearch (toLength truncate)
open RegExpReplace (NumberRead)
open RegExpQuery (Written)
open RegExpExec (Executes lastKey)
variable {S : Type} {ops : RegExpExec.Ops S} {q : Request} {i : Nat}
  {h t u v w z r : Heap S} {n size : Number}

def zeroCursor : Cursor := ⟨0,0,0⟩
def clamped (q : Request) : Cursor := ⟨q.subject.length,q.subject.length,1⟩

theorem overshoot (high : q.subject.length ≤ toLength (truncate n)) :
    stopAt q n = q.subject.length := Nat.min_eq_right high

theorem clamped_suffix (q : Request) : suffix q (clamped q) = emptyValue := by
  have drops : ∀ s : Text, s.drop s.length = [] := by
    intro s
    induction s with
    | nil => rfl
    | cons _ _ ih => exact ih
  unfold suffix clamped
  dsimp only
  rw [drops]
  rfl

theorem no_groups (small : toLength (truncate size) ≤ 1) (q : Request) :
    needed q 1 size = 0 := by
  rw [needed,Nat.sub_eq_zero_of_le small,Nat.min_eq_left (Nat.zero_le _)]

theorem clamped_first
    (subject : 0 < q.subject.length) (space : 1 < q.limit)
    (set : Written ops h q.splitter (cursorValue zeroCursor) (.normal (),t))
    (ran : Executes ops t q.splitter q.subject (.normal (some i),u))
    (read : NumberRead ops u q.splitter lastKey (.normal n,v))
    (high : q.subject.length ≤ toLength (truncate n))
    (push : Appended v q.array 0 emptyValue w)
    (length : NumberRead ops w i Assign.lengthKey (.normal size,z))
    (small : toLength (truncate size) ≤ 1) :
    Probe ops q zeroCursor h (.normal (some (clamped q)),z) := by
  refine .normal set (.normal ran ?_)
  rw [Accepted]
  refine .normal read ?_
  rw [Consumed,overshoot high,ite_eq_right (show q.subject.length ≠ zeroCursor.prev from Nat.ne_of_gt subject)]
  refine ⟨w,push,?_⟩
  rw [More,ite_eq_right (show zeroCursor.count+1 ≠ q.limit from Nat.ne_of_lt space)]
  refine .normal length ?_
  change Gathered ops q i q.subject.length 1 size z _
  rw [Gathered,no_groups small]
  refine ⟨Nat.zero_le _,?_⟩
  have endAt : resume q q.subject.length 1 = some (clamped q) := ite_eq_right (Nat.ne_of_lt space)
  rw [← endAt]
  exact .done

theorem clamped_result (fuel : Nat)
    (subject : 0 < q.subject.length)
    (firstMatch : Probe ops q zeroCursor h (.normal (some (clamped q)),z))
    (push : Appended z q.array 1 emptyValue r) :
    scan ops q (fuel+2) h = some (.normal (.object q.array),r) := by
  refine scan_iff.mpr ⟨_,(clamped q,r),.next (u := (clamped q,z)) ?_ (.stop ?_),rfl⟩
  · refine ⟨(.normal (some (clamped q)),z),?_,rfl⟩
    rw [Next,ite_eq_left (show (first h).1.index < q.subject.length from subject)]
    exact firstMatch
  · refine ⟨(.normal none,r),?_,rfl⟩
    change Next ops q (clamped q) z _
    rw [Next,ite_eq_right (show ¬(clamped q).index < q.subject.length from Nat.lt_irrefl _),clamped_suffix]
    exact ⟨r,push,rfl⟩

end JsProof.Objects.RegExpSplit
