import ObjectTypedSortSchedule

/-! ECMA-262 (2025) §23.1.3.30.1, §23.2.3.29, §23.2.3.33 and
§23.2.4.7. CompareTypedArrayElements calls a user comparator with
undefined and a pair of elements already collected. On abrupt completion
SortIndexedProperties immediately propagates the error, skipping every
later comparison and all destination writes. The list below describes
potential comparisons, not a promise that any comparison is made. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Order.Abort
open Values

structure Invocation where
  receiver : Value
  args : List Value

def issue (q : Query) : Invocation := ⟨.undef,[q.1,q.2]⟩

inductive Completion where
  | normal
  | testError
  deriving Repr, DecidableEq

structure Result where
  called : Nat
  history : List Invocation
  completion : Completion

/-- The callback first increments its local counter. A throw precedes
ToNumber on the return value and precedes the next comparison. -/
def run (throwAt : Nat) : Nat → List Query → Result
  | count, [] => ⟨count,[],.normal⟩
  | count, q :: qs =>
    if count+1 = throwAt then ⟨count+1,[issue q],.testError⟩
    else
      let next := run throwAt (count+1) qs
      { next with history := issue q :: next.history }

theorem first (q : Query) (qs : List Query) :
    run 1 0 (q :: qs) = ⟨1,[issue q],.testError⟩ := rfl

theorem no_more {q : Query} {qs rs : List Query} :
    run 1 0 (q :: qs) = run 1 0 (q :: rs) := rfl

theorem saved {throwAt count : Nat} {qs : List Query} :
    (run throwAt count qs).called = count + (run throwAt count qs).history.length := by
  induction qs generalizing count with
  | nil => rfl
  | cons q qs ih =>
    rw [run]
    split
    · rfl
    · change (run throwAt (count+1) qs).called = count + (_ :: _).length
      rw [ih,List.length_cons,Nat.add_assoc, Nat.add_comm 1]

theorem calls (qs : List Query) : (run 1 0 qs).called ≤ 1 := by
  cases qs
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem stop {xs : List Datum} {qs : List Query} (valid : Allowed xs qs) :
    (qs = [] ∧ run 1 0 qs = ⟨0,[],.normal⟩) ∨
    (∃ q rest, qs = q :: rest ∧ q.1 ∈ xs.map Value.primitive ∧
      q.2 ∈ xs.map Value.primitive ∧
      run 1 0 qs = ⟨1,[⟨.undef,[q.1,q.2]⟩],.testError⟩) := by
  cases qs with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons q rest =>
    obtain ⟨l,r⟩ := valid q (.head _)
    exact .inr ⟨q,rest,rfl,l,r,rfl⟩

theorem nonempty_iff (qs : List Query) :
    (run 1 0 qs).completion = .testError ↔ qs ≠ [] := by
  cases qs
  · exact ⟨(by intro h; cases h), fun h => False.elim (h rfl)⟩
  · exact ⟨(fun _ h => by cases h), fun _ => rfl⟩

end JsProof.Objects.TypedArrays.Order.Abort
