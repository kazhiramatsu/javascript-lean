import JSourceAccessPost

/-! The strict failure, and the exact signed cutoff where a formerly
    blocked assignment can install a new ordinary property. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {j : StringWrite} {mode enabled : Bool}
  {out : E .t_out} {l : T}

open Objects (Calls)
open JsProof.Test262.BoxedBrand (freshId)
variable {i : Nat}

theorem StringAccess.strict_failure (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (call : Calls BoxedBrand.State) (run : p.Run cfg true false out) :
    Objects.strictSet call (StringExotic.heap p.job.text) freshId (.string p.job.word)
      (.primitive p.job.value) (.object freshId) 3 = some (.typeError,StringExotic.heap p.job.text) ∧
    out.val = done (TypeErrorBox.outHeap p.job.before 2) (result "throw" (Total.Heap.address 2)) ∧
    ∀ post : E .t_state, ∀ x : Objects.Value, out.val ≠ normalOut post.val (.val x) :=
  StringRef.strict_failure p.job call ((p.steps project).mp run)

theorem StringAccess.blocked (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (key : p.job.word = ByteIndex.digits i) (inside : i < p.job.text.length)
    (small : i < 2147483648) :
    let result := StringRef.exit p.job true false
    p.Run cfg true false result ∧ p.Old cfg true result ∧
    (∀ out, p.Old cfg true out ↔ out = result) ∧
    ∀ enabled out, p.Run cfg true enabled out ↔ enabled = false ∧ out = result := by
  intro result
  have present := StringRef.index p.job key inside
  have earlier : p.job.prior = some (some (Objects.StringIndex.data p.job.text[i])) := by
    rw [StringWrite.prior,key]
    exact StringPut.prior p.job.size inside small
  have past : ∀ out, p.Old cfg true out ↔ out = result := by
    intro out
    rw [p.old_iff project,earlier]
    exact ⟨by rintro ⟨d,eq,endState⟩; cases eq; exact endState,fun eq => ⟨_,rfl,eq⟩⟩
  have now : ∀ enabled out, p.Run cfg true enabled out ↔ enabled = false ∧ out = result := by
    intro enabled out
    rw [p.run_iff project,present]
    cases enabled <;> simp [result]
  exact ⟨(now _ _).mpr ⟨rfl,rfl⟩,(past _).mpr rfl,past,now⟩

theorem StringAccess.vacant (p : StringAccess) (key : p.job.word = ByteIndex.digits i)
    (within : i < Objects.Arrays.maxLength) (after : p.job.text.length ≤ i) :
    p.job.current = none := by
  rw [StringWrite.current,key,Objects.StringIndex.own]
  have empty : (Objects.StringIndex.base (some 70) p.job.text).own
      (.string (ByteIndex.digits i)) = none := by
    change (if Objects.Assign.indexKey i = Objects.Assign.lengthKey then some _ else none) = _
    exact ite_eq_right (Objects.Arrays.indexKey_not_length within)
  rw [empty]
  apply (Objects.StringIndex.absent p.job.size).mpr
  intro n hit eq
  have same : i = n := NumberInput.injective.mp (congrArg units (Objects.Key.string.inj eq))
  exact Nat.not_lt_of_ge after (same.symm ▸ hit)

theorem StringAccess.signed_cut (p : StringAccess) (project : Projects (Execution.Derives cfg))
    (mode : Bool) (key : p.job.word = ByteIndex.digits 2147483648)
    (after : p.job.text.length ≤ 2147483648) :
    let result := StringRef.exit p.job mode true
    (∀ out, ¬ p.Old cfg mode out) ∧ p.Run cfg mode true result ∧
    result.val = normalOut p.job.commit.val (.val (.primitive p.job.value)) ∧
    p.Reads cfg mode true p.job.value := by
  intro result
  have absent := p.vacant key (by decide) after
  have earlier : p.job.prior = none := by
    rw [StringWrite.prior,key]
    exact (IndexReport.excluded _ _).mpr rfl
  have run : p.Run cfg mode true result :=
    (p.run_iff project).mpr ⟨by rw [absent]; rfl,rfl⟩
  refine ⟨?_,run,p.fresh project run⟩
  intro out past
  obtain ⟨_,eq,_⟩ := (p.old_iff project).mp past
  rw [earlier] at eq
  contradiction

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAccess.strict_failure
#print axioms JsProof.JSCert.Source.StringAccess.blocked
#print axioms JsProof.JSCert.Source.StringAccess.vacant
#print axioms JsProof.JSCert.Source.StringAccess.signed_cut
