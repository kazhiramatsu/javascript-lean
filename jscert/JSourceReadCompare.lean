import JSourceReadHistory

/-! The exact extensional agreement domain. A table hit shadows the
    index even at 2^31. On a miss the signed rule either stops there or
    loses a present higher character by returning undefined. -/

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

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open JsProof.Test262
open JsProof.Test262.StringExotic (Setup Assertion Subscript Program)
open JsProof.Test262.BoxedBrand (Receiver Family freshId World State)
variable {p : Setup} {a : Assertion} {x : Datum} {program : StringExotic.Program} {helpers : Bool}

variable {i : Nat}

theorem StringGet.digit_key (i : Nat) : StringExotic.available (ByteIndex.digits i) = true := by
  have bounds : ∀ u ∈ ByteIndex.digits i, 48 ≤ u ∧ u ≤ 57 := fun _ h => NumberInput.digit h
  cases e : ByteIndex.digits i with
  | nil => rfl
  | cons u rest =>
    rw [e] at bounds
    have range := bounds u (List.mem_cons_self ..)
    have digit : u = 48 ∨ u = 49 ∨ u = 50 ∨ u = 51 ∨ u = 52 ∨ u = 53 ∨
        u = 54 ∨ u = 55 ∨ u = 56 ∨ u = 57 := by omega
    rcases digit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem StringGet.obstructed (heap : StringGet.Heap st l o str)
    (miss : o.own (.string Restore.decimalUnits) = none) :
    ¬ StringGet.Unchanged cfg st cx l (NumberInput.valid 2147483648) := by
  intro same
  have valid := NumberInput.valid 2147483648
  obtain ⟨x,yields⟩ := heap.safe.primitive heap.layout.bound (ByteIndex.digits 2147483648)
  have found := StringGet.Call.get
    (StringGet.returns heap valid rfl (fun _ => StringGet.digit_key _) yields cfg cx)
  exact UniqueGet.blocked heap.layout rfl miss ((same _).mpr found)

theorem StringGet.lost (heap : StringGet.Heap st l o str)
    (miss : o.own (Assign.indexKey i) = none)
    (above : 2147483648 < i) (inside : i < str.length) :
    let q := F.spec_object_get_2 l (HeapReplay.key (NumberInput.valid i))
    (Execution.Derives cfg (.expr st cx q out) ↔ out.val = normalOut st.val (.val .undef)) ∧
    (StringGet.Call cfg (.expr st cx q out) ↔ out.val = normalOut st.val (units [str[i]])) := by
  intro q
  constructor
  · apply StringGet.prior_none heap (NumberInput.valid i) (StringGet.digit_key _)
    rw [UniqueGet.answerAt]
    change (match o.own (Assign.indexKey i) with
      | some d => some (some d)
      | none => IndexReport.answer str (ByteIndex.digits i)) = _
    rw [miss]
    exact IndexReport.beyond _ above
  · have hit : StringIndex.own str o (.string (ByteIndex.digits i)) = some (StringIndex.data str[i]) := by
      rw [StringIndex.own]
      change (match o.own (Assign.indexKey i) with
        | some d => some d
        | none => StringIndex.property str (Assign.indexKey i)) = _
      rw [miss]
      exact (StringIndex.property_iff heap.layout.bound).mpr ⟨i,inside,rfl,rfl⟩
    exact StringGet.iff heap (NumberInput.valid i) hit (fun eq => nomatch eq) .data

theorem StringGet.disagrees (heap : StringGet.Heap st l o str)
    (miss : o.own (Assign.indexKey i) = none)
    (above : 2147483648 < i) (inside : i < str.length) :
    ¬ StringGet.Unchanged cfg st cx l (NumberInput.valid i) := by
  intro same
  let old := StringGet.done st .undef
  have pair := StringGet.lost (cfg := cfg) (cx := cx) (out := old) heap miss above inside
  have eq := (StringGet.completed heap .undef).symm.trans
    (pair.2.mp ((same old).mp (pair.1.mpr (StringGet.completed heap _))))
  have absurd := (StringGet.determined
    (b := .primitive (.text [str[i]])) eq).2
  cases absurd

theorem StringGet.unchanged_iff (heap : StringGet.Heap st l o str) (valid : Text.Valid word) :
    StringGet.Unchanged cfg st cx l valid ↔
      (o.own (.string word) = none → word ≠ Restore.decimalUnits ∧
        ∀ i, i < str.length → word = ByteIndex.digits i → i < 2147483648) := by
  constructor
  · intro agree miss
    have allowed : word ≠ Restore.decimalUnits := by
      rintro rfl
      exact StringGet.obstructed heap miss agree
    refine ⟨allowed,?_⟩
    rintro i inside rfl
    have neq : i ≠ 2147483648 := fun eq => allowed (by rw [eq];rfl)
    by_cases small : i < 2147483648
    · exact small
    exact False.elim (StringGet.disagrees heap (i := i) miss (by omega) inside agree)
  · intro condition
    apply StringGet.matching heap valid
    rw [UniqueGet.answerAt,StringIndex.own]
    cases hit : o.own (.string word) with
    | some => rfl
    | none => exact (IndexReport.agreement _ _ heap.layout.bound).mpr (condition hit)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.digit_key
#print axioms JsProof.JSCert.Source.StringGet.obstructed
#print axioms JsProof.JSCert.Source.StringGet.lost
#print axioms JsProof.JSCert.Source.StringGet.disagrees
#print axioms JsProof.JSCert.Source.StringGet.unchanged_iff
