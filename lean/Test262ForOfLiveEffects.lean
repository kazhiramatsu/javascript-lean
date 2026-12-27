import Test262ForOfLiveRun

/-!
One-step consequences for the actual cursor after an insertion,
an in-place update, a deletion followed by reinsertion and an array
push followed by pop. The cursor is paused, not a completed iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Live
open JsProof.Objects

theorem fresh_after_pause {xs : Keyed.Table} {paired k} (missing : Keyed.lookup k xs = none)
    (v : Atom) : Pull (.keyed paired (Keyed.write k v xs)) xs.length
      (.item (if paired then .pair k v else .one k) (xs.length+1)) := by
  rw [Keyed.append_fresh missing]
  exact .keys (Keyed.next_after_append _ _)

/-- On resuming after the previous final physical slot, updating
an existing key does not repeat the key. Removing it first does. -/
theorem existing_after_pause {xs : Keyed.Table} {paired k old}
    (valid : Keyed.Valid registered (keyedKind paired) xs)
    (hit : Keyed.lookup k xs = some old) (v : Atom) :
    Pull (.keyed paired (Keyed.write k v xs)) xs.length .done ∧
    Pull (.keyed paired (Keyed.write k v (Keyed.erase k xs))) xs.length
      (.item (if paired then .pair k v else .one k) (xs.length+1)) := by
  obtain ⟨_,same,_,physical⟩ := Keyed.existing_counts hit v
  constructor
  · apply exhausted_keys.mpr
    rw [← same,List.drop_length]
    rfl
  · rw [← physical]
    exact fresh_after_pause (valid.absent k) v

theorem fresh_index (xs : List Atom) (x : Atom) :
    Pull (.array (xs ++ [x])) xs.length (.item (.one x) (xs.length+1)) :=
  .index (tail := []) List.drop_left

theorem push_pop (xs : List Atom) (x : Atom) :
    Pull (.array ((xs ++ [x]).dropLast)) xs.length .done := by
  apply Pull.endOf
  rw [List.dropLast_concat,List.drop_length]

theorem visited {b s x xs t} (h : Iterated b s (x::xs) t) :
    ∃ j d, Pull s.data s.cursor (.item x j) ∧ s.expected.current = some x ∧
      Edited s.data (b.edits s.expected.next) d ∧ Iterated b (s.resume j d) xs t := by
  cases h with
  | more next checked changes rest => exact ⟨_,_,next,checked,changes,rest⟩

/-- If the comparison after the shift sees null, no guarded edit
can change the collection before the following pull. -/
theorem guard_skips {b s x xs t} (h : Iterated b s (x::xs) t) (guarded : b.guarded = true)
    (empty : s.expected.next.nonNull = false) :
    ∃ j, Pull s.data s.cursor (.item x j) ∧ Iterated b (s.resume j s.data) xs t := by
  obtain ⟨j,d,next,_,changes,rest⟩ := visited h
  rw [Body.edits,guarded,empty] at changes
  cases changes
  exact ⟨j,next,rest⟩

end JsProof.Test262.ForOf.Live
