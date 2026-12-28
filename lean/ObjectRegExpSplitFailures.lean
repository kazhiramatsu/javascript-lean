import ObjectRegExpSplit

/-! ECMA-262 (2025) §22.2.6.14 step 19. Abrupt completion after
a partial output retains all writes through the failing read. These
reductions hold for every dynamic exec, setter and getter. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpExec (lastKey Executes)
open RegExpQuery (Written)
open RegExpReplace (NumberRead)
open Assign (indexKey lengthKey)
variable {S : Type} {ops : RegExpExec.Ops S} {q : Request} {x : Cursor}
  {h t u v w z : Heap S} {i e : Nat}

theorem setter_threw
    (set : Written ops h q.splitter (cursorValue x) (.throwValue error,t)) :
    probe ops q x h = some (.throwValue error,t) :=
  probe_iff.mpr (.thrown set)

theorem exec_threw
    (set : Written ops h q.splitter (cursorValue x) (.normal (),t))
    (ran : Executes ops t q.splitter q.subject (.throwValue error,u)) :
    probe ops q x h = some (.throwValue error,u) :=
  probe_iff.mpr (.normal set (.thrown ran))

theorem cursor_threw
    (set : Written ops h q.splitter (cursorValue x) (.normal (),t))
    (ran : Executes ops t q.splitter q.subject (.normal (some i),u))
    (read : NumberRead ops u q.splitter lastKey (.throwValue error,v)) :
    probe ops q x h = some (.throwValue error,v) :=
  probe_iff.mpr (.normal set (.normal ran (.thrown read)))

theorem cursor_symbol
    (set : Written ops h q.splitter (cursorValue x) (.normal (),t))
    (ran : Executes ops t q.splitter q.subject (.normal (some i),u))
    (read : NumberRead ops u q.splitter lastKey (.typeError,v)) :
    probe ops q x h = some (.typeError,v) :=
  probe_iff.mpr (.normal set (.normal ran (.typeError read)))

theorem capture_two_threw
    (first : Appended h q.array x.count (gap q x) t)
    (room : x.count+1 ≠ q.limit)
    (size : NumberRead ops t i lengthKey (.normal n,u))
    (next : needed q (x.count+1) n = k + 2)
    (budget : k + 2 ≤ q.capacity)
    (read : RegExpExec.Read ops u i (indexKey 1) (.normal a,v))
    (push : Appended v q.array (x.count+1) a w)
    (fail : RegExpExec.Read ops w i (indexKey 2) (.throwValue error,z)) :
    separator ops q x i e h = some (.throwValue error,z) := by
  refine separator_iff.mpr ⟨t,first,?_⟩
  rw [More,ite_eq_right room]
  refine .normal size ?_
  rw [Gathered,next]
  exact ⟨budget,.next read push (.thrown fail)⟩

theorem capture_one_limit
    (first : Appended h q.array x.count (gap q x) t)
    (room : x.count+1 ≠ q.limit)
    (size : NumberRead ops t i lengthKey (.normal n,u))
    (next : needed q (x.count+1) n = 1)
    (budget : 1 ≤ q.capacity)
    (read : RegExpExec.Read ops u i (indexKey 1) (.normal a,v))
    (push : Appended v q.array (x.count+1) a w)
    (full : x.count+2 = q.limit) :
    separator ops q x i e h = some (.normal none,w) := by
  refine separator_iff.mpr ⟨t,first,?_⟩
  rw [More,ite_eq_right room]
  refine .normal size ?_
  rw [Gathered,next]
  refine ⟨budget,.next read push ?_⟩
  have endAt : resume q e (x.count+2) = none := ite_eq_left full
  rw [← endAt]
  exact .done

end JsProof.Objects.RegExpSplit
