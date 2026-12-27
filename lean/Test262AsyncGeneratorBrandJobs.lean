import Test262AsyncGeneratorBrandPrefix
import Test262AsyncGeneratorBrandVisits

/-!
An arbitrary source index determines one observed call, including its actual method lookup, missing slots and initial TypeError. Even if two indices use the same argument, the rejected requests and thrown exceptions have distinct identities. No successful run can satisfy a RangeError expectation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorBrand
variable {p : Program} {s t : World} {js : List Job}

theorem at_index (before : List Call) (c : Call) (after : List Call) (i : Nat) :
    probe (i+before.length) c.expected ∈ tests i (before ++ c :: after) := by
  induction before generalizing i with
  | nil => exact .head _
  | cons x xs ih =>
    have tail := ih (i+1)
    rw [Nat.succ_add] at tail
    exact .tail _ tail

theorem called (ok : AsyncEdge.Execution p.driver s js t)
    {before after : List Call} {c : Call} (eq : p.calls = before ++ c :: after) :
    c.Observed before.length js ∧
    s.tasks.lookup (request before.length) = some (.settled (fault before.length)) ∧
    t.tasks.lookup (request before.length) = some (.settled (fault before.length)) := by
  obtain ⟨valid,settled⟩ := initial_rejections ok.start eq
  obtain ⟨_,_,change⟩ := ok.queue
  have seen : probe before.length c.expected ∈ js := by
    obtain ⟨_,order⟩ := first_wave ok
    rw [order,eq]
    have member := at_index before c after 0
    rw [Nat.zero_add] at member
    exact List.mem_append_left _ member
  have good := (completed ok).checked _ seen
  change (decide (fault before.length = fault before.length) && c.expected.accepts) = true at good
  rw [Bool.and_eq_true] at good
  exact ⟨⟨dispatched _,incompatible _,c.issues _,seen,(expected _).mp good.2⟩,
    settled,change.retain valid settled⟩

theorem wrong_constructor {before after : List Call} {c : Call}
    (eq : p.calls = before ++ c :: after) (ctor : c.expected = .range) : ¬ p.Passes := by
  rintro ⟨_,_,_,ok⟩
  obtain ⟨⟨_,_,_,_,accepted⟩,_,_⟩ := called ok eq
  rw [ctor] at accepted
  cases accepted with
  | inl h | inr h => cases h

theorem distinct_requests {i j : Nat} (h : i < j) :
    request i < request j ∧ fault i ≠ fault j := by
  refine ⟨Nat.add_lt_add h h,?_⟩
  intro eq
  exact Nat.ne_of_lt h (Async.Value.object.inj (Async.Outcome.rejected.inj eq))

end JsProof.Test262.AsyncGeneratorBrand
