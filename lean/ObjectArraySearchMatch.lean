import ObjectArraySearchScan

/-! Minimality and coverage. Before the first successful comparison or
exception every preceding visited slot is absent or compares unequal.
On a miss the entire window has been exhausted. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySearch

variable {S : Type}

inductive Prefix (q : Query S) : Heap S → Nat → Heap S → Nat → Prop where
  | empty : Prefix q h p h p
  | more : p < q.window.count → q.atPosition h p = some (observed,t) →
      (observed = .normal none ∨ ∃ v, observed = .normal (some v) ∧
        equal q.method v q.needle = false) →
      Prefix q t (p+1) final pos → Prefix q h p final pos

variable {q : Query S} {h t : Heap S} {p pos k : Nat} {out : Trail S}

theorem Prefix.bound (prior : Prefix q h p t pos) (start : p ≤ q.window.count) :
    pos ≤ q.window.count := by
  induction prior with
  | empty => exact start
  | more valid _ _ _ ih => exact ih valid

theorem Visits.split (steps : Visits q h p out) :
    ∃ prior stop, Prefix q h p prior stop ∧
      ((¬ stop < q.window.count) ∧ prior = out.heap ∧ out.result = .normal none ∨
      stop < q.window.count ∧ ∃ observed,
        q.atPosition prior stop = some (observed,out.heap) ∧
        q.stop stop observed = some out.result) := by
  induction steps with
  | done finished => exact ⟨_,_,.empty,.inl ⟨finished,rfl,rfl⟩⟩
  | stop valid observed endAt => exact ⟨_,_,.empty,.inr ⟨valid,_,observed,endAt⟩⟩
  | more valid observed missed _ ih =>
    obtain ⟨prior,stop,rest,endAt⟩ := ih
    exact ⟨prior,stop,.more valid observed (skipped_iff.mp missed) rest,endAt⟩

theorem Visits.first (steps : Visits q h p out) (found : out.result = .normal (some k)) :
    ∃ prior stop v, Prefix q h p prior stop ∧ stop < q.window.count ∧
      k = q.window.index stop ∧ k < q.window.length ∧
      q.atPosition prior stop = some (.normal (some v),out.heap) ∧
      equal q.method v q.needle = true := by
  obtain ⟨prior,stop,skipped,finished|hit⟩ := steps.split
  · rw [finished.2.2] at found
    cases found
  · obtain ⟨valid,observed,probe,endAt⟩ := hit
    rw [found] at endAt
    obtain ⟨rfl,v,rfl,eq⟩ := hit_iff.mp endAt
    exact ⟨prior,stop,v,skipped,valid,rfl,Window.within valid,probe,eq⟩

private theorem cannot_miss {observed : Completion (Option Value)}
    (eq : q.stop p observed = some (.normal none)) : False := by
  cases observed with
  | normal x =>
    cases x with
    | none => cases eq
    | some v =>
      rw [Query.stop,decideStep] at eq
      split at eq <;> cases eq
  | _ => cases eq

theorem Visits.miss (steps : Visits q h 0 out) (miss : out.result = .normal none) :
    Prefix q h 0 out.heap q.window.count := by
  obtain ⟨prior,stop,skipped,finished|hit⟩ := steps.split
  · obtain ⟨reached,rfl,_⟩ := finished
    have same := Nat.le_antisymm (skipped.bound (Nat.zero_le _)) (Nat.le_of_not_lt reached)
    rw [same] at skipped
    exact skipped
  · obtain ⟨_,_,_,endAt⟩ := hit
    rw [miss] at endAt
    exact False.elim (cannot_miss endAt)

theorem Visits.exception {error : Value} (steps : Visits q h p out)
    (failed : out.result = .throwValue error) :
    ∃ prior stop, Prefix q h p prior stop ∧ stop < q.window.count ∧
      q.atPosition prior stop = some (.throwValue error,out.heap) := by
  obtain ⟨prior,stop,skipped,finished|hit⟩ := steps.split
  · rw [finished.2.2] at failed
    cases failed
  · obtain ⟨valid,observed,probe,endAt⟩ := hit
    rw [failed] at endAt
    refine ⟨prior,stop,skipped,valid,?_⟩
    cases observed with
    | typeError => cases endAt
    | throwValue => cases endAt; exact probe
    | normal x =>
      cases x with
      | none => cases endAt
      | some v =>
        rw [Query.stop,decideStep] at endAt
        split at endAt <;> cases endAt

end JsProof.Objects.ArraySearch
