import ObjectArrayCopyReads

/-!
Insertions commit a data property without reading the source.
An indexed transfer preserves the heap returned from a getter as the
input heap to CreateDataPropertyOrThrow.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayRange.Copying
open Values

variable {S : Type}

inductive Transfers (ops : Ops S) : Heap S → List Nat → Heap S → Prop where
  | done : Transfers ops h [] h
  | insert : ops.edit.create h target j v = some (.normal (),u) →
      Transfers ops u rest t → Transfers ops h rest t
  | copy : ops.edit.base.get h source (Assign.indexKey k) = some (.normal value,u) →
      ops.edit.create u target j value = some (.normal (),v) → Transfers ops v rest t →
      Transfers ops h (k::rest) t

variable {ops : Ops S} {h t : Heap S} {jobs : List Action}

theorem transfers (ok : Steps ops h jobs (.normal (),t)) (copies : jobs.all direct = true) :
    Transfers ops h (keys jobs) t := by
  induction jobs generalizing h with
  | nil => cases ok; exact .done
  | cons job jobs ih =>
    cases ok with
    | more first rest =>
      obtain ⟨valid,tail⟩ := Bool.and_eq_true_iff.mp copies
      have later := ih rest tail
      cases job with
      | edit | exchange => cases valid
      | create => exact .insert first later
      | dense =>
        obtain ⟨⟨result,_⟩,read,write⟩ := Assign.bind_some_iff.mp first
        cases result with
        | normal => exact .copy read write later
        | _ => cases write

theorem descending {source target n}
    (ok : Steps ops h (Plan.reversed source target n).script (.normal (),t)) :
    Transfers ops h ((List.range n).map (fun j => n-1-j)) t := by
  rw [← (backwards source target n).1]
  exact transfers ok (backwards ..).2

theorem cut {p : ArrayEdit.Plan} (ok : Steps ops h (Plan.spliced p).script (.normal (),t)) :
    ∃ slots, Transfers ops h slots t ∧
      (∀ k, p.start ≤ k → k < p.start+p.count → k ∉ slots) :=
  ⟨_,transfers ok (spliced p).2,omitted p⟩

theorem substitute {source target n k replacement}
    (ok : Steps ops h (Plan.replaced source target n k replacement).script (.normal (),t)) :
    ∃ slots, Transfers ops h slots t ∧ k ∉ slots :=
  ⟨_,transfers ok (replaced ..).2,no_old_value source target n k replacement⟩

end JsProof.Objects.ArrayRange.Copying
