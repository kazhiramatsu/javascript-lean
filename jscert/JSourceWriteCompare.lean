import JSourceWriteOld

/-! Each permitted write reaches the same outcome as the earlier
    typed method exactly when a prior own query would agree. This
    also characterizes agreement for the ordinary Get on the same
    initial receiver. The check inspects ordinary properties first. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {cx : E .t_execution_ctx} {out : E .t_out}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {mode : Bool} {post : E .t_state}

variable {enabled : Bool} {call : Calls BoxedBrand.State} {old : Descriptor} {i : Nat}

variable {str word : Text} {o : Object} {st : E .t_state} {l : E .t_object_loc}

/-- An array-index decoder suffices under the stated length bound.
    The one blocked spelling matters even for an empty wrapper. -/
def StringWrite.check (len : Nat) (word : Text) : Bool :=
  decide (word ≠ Restore.decimalUnits) &&
    match StringIndex.index (.string word) with
    | none => true
    | some i => decide (i < len → i < 2147483648)

theorem StringWrite.check_iff {len : Nat} (bound : len ≤ Arrays.maxLength) :
    StringWrite.check len word = true ↔ word ≠ Restore.decimalUnits ∧
      ∀ i, i < len → word = ByteIndex.digits i → i < 2147483648 := by
  rw [StringWrite.check,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro h i hit rfl
    rw [show StringIndex.index (.string (ByteIndex.digits i)) = some i from
      StringIndex.index_of (Nat.lt_of_lt_of_le hit bound)] at h
    exact of_decide_eq_true h hit
  intro all
  cases eq : StringIndex.index (.string word) with
  | none => rfl
  | some i =>
    exact decide_eq_true fun hit => all i hit (Key.string.inj (StringIndex.index_iff.mp eq).2)

def StringWrite.stable (o : Object) (str word : Text) : Bool :=
  (o.own (.string word)).isSome || StringWrite.check str.length word

theorem StringWrite.stable_iff (bound : str.length ≤ Arrays.maxLength) :
    StringWrite.stable o str word = true ↔
      UniqueGet.answerAt o str word = some (StringIndex.own str o (.string word)) := by
  rw [StringWrite.stable,UniqueGet.answerAt,StringIndex.own]
  cases o.own (.string word) with
  | some d => exact iff_of_true rfl rfl
  | none => exact (StringWrite.check_iff bound).trans (IndexReport.agreement str word bound).symm

theorem StringWrite.get_iff (heap : StringGet.Heap st l o str) (valid : Text.Valid word) :
    StringWrite.stable o str word = true ↔ StringGet.Unchanged cfg st cx l valid := by
  rw [StringGet.unchanged_iff heap valid,StringWrite.stable]
  cases o.own (.string word) with
  | some d => exact iff_of_true rfl (fun h => nomatch h)
  | none => exact (StringWrite.check_iff heap.layout.bound).trans ⟨fun h _ => h,fun h => h rfl⟩

def StringWrite.Unchanged (j : StringWrite) (cfg : Input) (cx : E .t_execution_ctx)
    (mode : Bool) : Prop :=
  ∀ out, j.Original cfg cx mode out ↔ ∃ enabled, j.Run cfg cx mode enabled out

theorem StringWrite.compatible (j : StringWrite) :
    j.prior = some j.current ↔ j.Unchanged cfg cx mode := by
  constructor
  · intro same out
    rw [j.previous same]
    exact ⟨fun h => ⟨_,j.run_iff.mpr ⟨rfl,h⟩⟩,by
      rintro ⟨enabled,run⟩
      obtain ⟨rfl,eq⟩ := j.run_iff.mp run
      exact eq⟩
  · intro same
    have run := (same _).mpr ⟨_,j.total cfg cx mode⟩
    obtain ⟨d,seen,eq⟩ := j.original_iff.mp run
    cases d with
    | some d => rw [j.hit seen]; exact seen
    | none =>
      cases present : j.current with
      | none => exact seen
      | some d =>
        rw [present] at eq
        exact (StringAdd.changed j.heap j.name (j.miss seen) j.value mode eq.symm).elim

theorem StringWrite.put_iff (j : StringWrite) :
    StringWrite.stable (StringIndex.base (some 70) j.text) j.text j.word = true ↔
      j.Unchanged cfg cx mode :=
  (StringWrite.stable_iff j.size).trans j.compatible

theorem StringWrite.same_key (j : StringWrite) :
    j.Unchanged cfg cx mode ↔ StringGet.Unchanged cfg j.before cx j.ptr j.name :=
  j.put_iff.symm.trans (StringWrite.get_iff j.heap j.name)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringWrite.check_iff
#print axioms JsProof.JSCert.Source.StringWrite.stable_iff
#print axioms JsProof.JSCert.Source.StringWrite.get_iff
#print axioms JsProof.JSCert.Source.StringWrite.compatible
#print axioms JsProof.JSCert.Source.StringWrite.put_iff
#print axioms JsProof.JSCert.Source.StringWrite.same_key
