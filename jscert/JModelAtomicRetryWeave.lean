import JModelAtomicRetryMemory

/-!
An arrival inspects its own wait location. Each counter event instead
reads the shared counter. The VM checks the atomic flag and commits
the record at the corresponding span during the same interleaving.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryWeave
open Test262 Test262.AtomicRetry
open Objects.DataViews (Bytes Span)
open Flow.Linear (Code machine insist)
open AsyncWaitInput (guard_iff)
open AtomicRetryMemory (record record_iff)
variable {v : AtomicAgent.View} {h t : Bytes} {α : Type} {b : Cells v α}
    {ops : List (α ⊕ AtomicCell.Record)}

def step (b : Cells v α) : α ⊕ AtomicCell.Record → Code Bytes Unit
  | .inl x =>
    let r := AtomicImmediate.inspected v.layout 0
    insist r.call.step.atomic (record v.format (b.word x) r)
  | .inr r => insist r.call.step.atomic (record v.format b.count r)

def Run (b : Cells v α) (ops : List (α ⊕ AtomicCell.Record)) (h t : Bytes) :=
  Flow.Runs machine (Flow.Series.compile (step b) ops) h () t

theorem run_iff : Run b ops h t ↔ Joint b ops h t := by
  unfold Run
  induction ops generalizing h with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ .nil,fun ok => by cases ok; rfl⟩
  | cons op ops ih =>
    rw [Flow.Series.cons]
    cases op with
    | inl x =>
      constructor
      · rintro ⟨mid,first,more⟩
        obtain ⟨atomic,ran⟩ := guard_iff.mp first
        obtain ⟨before,checked,rfl⟩ := record_iff.mp ran
        exact .enter before checked atomic (ih.mp more)
      · intro h
        cases h with
        | enter before checked atomic tail =>
          exact ⟨_,guard_iff.mpr ⟨atomic,record_iff.mpr ⟨before,checked,rfl⟩⟩,ih.mpr tail⟩
    | inr r =>
      constructor
      · rintro ⟨mid,first,more⟩
        obtain ⟨atomic,ran⟩ := guard_iff.mp first
        obtain ⟨before,checked,rfl⟩ := record_iff.mp ran
        exact .count before checked atomic (ih.mp more)
      · intro h
        cases h with
        | count before checked atomic tail =>
          exact ⟨_,guard_iff.mpr ⟨atomic,record_iff.mpr ⟨before,checked,rfl⟩⟩,ih.mpr tail⟩

end JsProof.JSCert.Registered.AtomicRetryWeave
