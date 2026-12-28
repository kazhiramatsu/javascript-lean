import ObjectRegExpSplitProbe

/-! Progress in the presence of custom exec methods. A supplied
end offset may even move backwards. Each continuing iteration
strictly increases either the number of output entries, or the trial
position with the same number of entries. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpSplit
open RegExpExec (Ops)
variable {S : Type} {ops : Ops S} {q : Request} {x y : Cursor} {h t : Heap S}

def Valid (q : Request) (x : Cursor) :=
  x.prev ≤ x.index ∧ x.index ≤ q.subject.length ∧ x.count < q.limit

def Progress (q : Request) (x y : Cursor) :=
  Valid q y ∧ (x.count < y.count ∨ (x.count = y.count ∧ x.index < y.index))

theorem skip_valid (ok : Valid q x) (lt : x.index < q.subject.length) :
    Progress q x (skip q x) := by
  obtain ⟨more,prev,count⟩ := skip_progress q x
  refine ⟨⟨by rw [prev];exact Nat.le_trans ok.1 (Nat.le_of_lt more),?_,
    by rw [count];exact ok.2.2⟩,.inr ⟨count.symm,more⟩⟩
  change RegExpExec.advance q.subject x.index q.full ≤ q.subject.length
  by_cases endPos : q.subject.length ≤ x.index+1
  · rw [RegExpExec.past endPos];exact lt
  · rw [RegExpExec.advance]
    split
    · exact Nat.lt_of_not_ge endPos
    · exact lt

theorem separator_progress (ok : Valid q x) (endPos : e ≤ q.subject.length)
    (done : Separator ops q x i e h (.normal (some y),t)) : Progress q x y := by
  obtain ⟨u,_,tail⟩ := done
  rw [More] at tail
  split at tail
  next => cases tail
  next =>
    cases tail with
    | @normal len _ _ _ got =>
      have eq := copied_count got.2
      rw [resume] at eq
      split at eq
      next => cases eq
      next ne =>
        cases eq
        exact ⟨⟨Nat.le_refl _,endPos,Nat.lt_of_le_of_ne (needed_bounded ok.2.2 len) ne⟩,
          .inl (Nat.le_add_right _ _)⟩

theorem progress (ok : Valid q x) (lt : x.index < q.subject.length)
    (done : Probe ops q x h (.normal (some y),t)) : Progress q x y := by
  cases done with
  | normal _ next =>
    cases next with
    | @normal result _ _ _ tail =>
      cases result with
      | none =>
        rw [Accepted] at tail
        cases tail
        exact skip_valid ok lt
      | some i =>
        rw [Accepted] at tail
        cases tail with
        | normal _ action =>
          rw [Consumed] at action
          split at action
          next => cases action;exact skip_valid ok lt
          next => exact separator_progress ok (Nat.min_le_right _ _) action

end JsProof.Objects.RegExpSplit
