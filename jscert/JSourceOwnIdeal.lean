import JSourceOwnIff

/-! An independent idealized decimal string-index rule. This file
    separates the 2^32-1 ceiling of the pinned array-index recognizer
    from the larger ECMAScript string-length ceiling 2^53-1. The ideal
    is a mathematical characterization of canonical decimal positions.
    JavaScript number printing and host allocation lie outside its scope. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Invariant Typed.Invariant.Window Typed.Invariant.Script.Global
open Typed.Invariant.Control Typed.Routing

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Script.StringSteps

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
variable {word str : Text} {locn : T}

open Typed.Total.Heap
variable {l : E .t_object_loc} {o : Object} {c m : T} {out : Getter}

/-- The candidate by itself is untrusted. Compare the complete original
    sequence against its decimal expansion, including UTF-16 code units. -/
def StringOwn.Ideal.position (word : Text) :=
  ((String.ofList (word.map Char.ofNat)).toNat?).getD 0

def StringOwn.Ideal.property (str word : Text) : Option Descriptor :=
  let i := StringOwn.Ideal.position word
  if h : i < str.length then
    if word = ByteIndex.digits i then some (StringIndex.data str[i]) else none
  else none

theorem StringOwn.Ideal.hit {d : Descriptor} :
    StringOwn.Ideal.property str word = some d ↔
    ∃ i, ∃ h : i < str.length, word = ByteIndex.digits i ∧ d = StringIndex.data str[i] := by
  unfold StringOwn.Ideal.property
  dsimp only
  constructor
  · split
    next h =>
      split
      next eq => exact fun seen => ⟨_,h,eq,(Option.some.inj seen).symm⟩
      next => intro seen; cases seen
    next => intro seen; cases seen
  · rintro ⟨i,h,rfl,rfl⟩
    have eq : StringOwn.Ideal.position (ByteIndex.digits i) = i := by
      rw [StringOwn.Ideal.position,NumberInput.rendered,NumberInput.magnitude]
      rfl
    rw [eq,dite_eq_left h,ite_eq_left rfl]

theorem StringOwn.Ideal.bounded {d : Descriptor} :
    StringIndex.property str (.string word) = some d ↔
    ∃ i, ∃ h : i < str.length, word = ByteIndex.digits i ∧ i < Arrays.maxLength ∧
      d = StringIndex.data str[i] := by
  constructor
  · intro seen
    rw [StringIndex.property] at seen
    cases key : StringIndex.index (.string word) with
    | none => rw [key] at seen; cases seen
    | some i =>
      rw [key] at seen
      change (Text.unitAt str i >>= fun u => some (StringIndex.data u)) = some d at seen
      by_cases h : i < str.length
      · rw [Text.unitAt_get h] at seen
        cases seen
        obtain ⟨bound,eq⟩ := StringIndex.index_iff.mp key
        exact ⟨i,h,Key.string.inj eq,bound,rfl⟩
      · rw [Text.unitAt,dite_eq_right h] at seen
        cases seen
  · rintro ⟨i,h,rfl,small,rfl⟩
    have eq : StringIndex.index (.string (ByteIndex.digits i)) = some i :=
      StringIndex.index_of small
    rw [StringIndex.property,eq]
    change (Text.unitAt str i >>= fun u => some (StringIndex.data u)) = _
    rw [Text.unitAt_get h]
    rfl

theorem StringOwn.Ideal.agreement (str word : Text) :
    StringIndex.property str (.string word) = StringOwn.Ideal.property str word ↔
    ∀ i, i < str.length → word = ByteIndex.digits i → i < Arrays.maxLength := by
  constructor
  · intro same i hit key
    have seen : StringOwn.Ideal.property str word = some (StringIndex.data str[i]) :=
      StringOwn.Ideal.hit.mpr ⟨_,hit,key,rfl⟩
    obtain ⟨j,_,digits,small,_⟩ := StringOwn.Ideal.bounded.mp (same.trans seen)
    have eq : i = j := NumberInput.injective.mp (congrArg units (key.symm.trans digits))
    exact eq.symm ▸ small
  · intro all
    apply Option.ext
    intro d
    rw [StringOwn.Ideal.hit,StringOwn.Ideal.bounded]
    exact ⟨fun ⟨i,h,k,_,d⟩ => ⟨i,h,k,d⟩,fun ⟨i,h,k,d⟩ => ⟨i,h,k,all i h k,d⟩⟩

theorem StringOwn.Ideal.all_keys (str : Text) :
    (∀ word, Text.Valid word →
      StringIndex.property str (.string word) = StringOwn.Ideal.property str word) ↔
    str.length ≤ Arrays.maxLength := by
  constructor
  · intro all
    apply Nat.le_of_not_lt
    intro long
    exact Nat.lt_irrefl _ ((StringOwn.Ideal.agreement _ _).mp
      (all _ (NumberInput.valid Arrays.maxLength)) _ long rfl)
  · exact fun small word _ => (StringOwn.Ideal.agreement _ _).mpr
      (fun _ h _ => Nat.lt_of_lt_of_le h small)

theorem StringOwn.ideal (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (miss : o.own (.string word) = none) :
    StringOwn.Derives cfg st cx l (HeapReplay.key valid) out ↔
    out.val = answer st.val (readDescriptor (StringOwn.Ideal.property str word)) := by
  rw [StringOwn.iff layout valid,StringIndex.own,miss]
  change out.val = answer st.val (readDescriptor (StringIndex.property str (.string word))) ↔ _
  rw [(StringOwn.Ideal.all_keys _).mpr layout.bound _ valid]

/-- First length missed by the pinned property function. The witness
    is symbolic and does not allocate or normalize 2^32 list cells. -/
theorem StringOwn.Ideal.first {u : Nat} (unit : u < 65536) :
    let s : Text := List.replicate (Arrays.maxLength + 1) u
    let k := ByteIndex.digits Arrays.maxLength
    Text.Valid s ∧ s.length = 4294967296 ∧ s.length ≤ 9007199254740991 ∧
    StringOwn.Ideal.property s k = some (StringIndex.data u) ∧
    StringIndex.property s (.string k) = none ∧
    ∀ t : Text, t.length < s.length → ∀ key, Text.Valid key →
      StringIndex.property t (.string key) = StringOwn.Ideal.property t key := by
  intro s k
  have size : s.length = Arrays.maxLength + 1 := List.length_replicate
  have hit : Arrays.maxLength < s.length := size.symm ▸ Nat.lt_succ_self _
  refine ⟨?_,size,?_,?_,?_,?_⟩
  · intro x member
    have eq : x = u := List.eq_of_mem_replicate member
    exact eq.symm ▸ unit
  · rw [size]; decide
  · exact StringOwn.Ideal.hit.mpr ⟨_,hit,rfl,congrArg StringIndex.data
      (List.getElem_replicate hit).symm⟩
  · cases seen : StringIndex.property s (.string k) with
    | none => rfl
    | some d =>
      obtain ⟨i,_,key,small,_⟩ := StringOwn.Ideal.bounded.mp seen
      have eq : Arrays.maxLength = i := NumberInput.injective.mp (congrArg units key)
      exact False.elim (Nat.ne_of_lt small eq.symm)
  · intro t shorter
    exact (StringOwn.Ideal.all_keys t).mpr (by omega)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringOwn.Ideal.hit
#print axioms JsProof.JSCert.Source.StringOwn.Ideal.bounded
#print axioms JsProof.JSCert.Source.StringOwn.Ideal.agreement
#print axioms JsProof.JSCert.Source.StringOwn.Ideal.all_keys
#print axioms JsProof.JSCert.Source.StringOwn.ideal
#print axioms JsProof.JSCert.Source.StringOwn.Ideal.first
