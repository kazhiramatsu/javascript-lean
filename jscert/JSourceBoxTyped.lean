import JSourceBoxLookup
import Test262TypedSetPrimitive

/-! The pinned typed-array source model materializes each string field
    in an actual object. The port stores only the ordinary length field
    and computes character descriptors dynamically. The comparison
    concerns all own string keys, with distinct prototype identities. -/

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


open JsProof.Test262
open TypedSetPrimitive (Memory)
variable {cfg : Input} {cx : E .t_execution_ctx}
  {str word : Text} {h t : Memory} {i : ObjectId} {o : Object} {out : Getter}

abbrev StringBox.Wrapper (h : Memory) (str : Text) (i : ObjectId) (t : Memory) (o : Object) :=
  TypedSetPrimitive.Boxed h (.primitive (.text str)) i t o

theorem StringBox.domain (box : StringBox.Wrapper h str i t o) : Created str := by
  have wrapped := box.wrapped
  rw [Assign.wrapper] at wrapped
  split at wrapped
  next allowed => exact JsProof.Test262.StringExotic.created (decide_eq_true allowed)
  next => cases wrapped

theorem StringBox.modern (box : StringBox.Wrapper h str i t o) (k : Objects.Key) :
    o.own k = StringIndex.own str (StringIndex.base (some 70) str) k := by
  rw [StringIndex.wrapper box.wrapped]
  rfl

theorem StringBox.observed (box : StringBox.Wrapper h str i t o) (valid : Text.Valid word) :
    let good := (StringBox.domain box).valid
    StringOwn.Derives cfg (StringBox.final good) cx (StringBox.pointer good)
      (HeapReplay.key valid) out ↔
    out.val = answer (StringBox.final good).val (readDescriptor (o.own (.string word))) := by
  intro good
  rw [StringBox.modern box, StringOwn.iff (StringBox.layout good (StringBox.domain box).size) valid]

/-- A shared reply includes a Typed derivation, an Execution derivation
    and the replacement at exactly the same heap, request and output. -/
def StringBox.Common (cfg : Input) (cx : E .t_execution_ctx)
    (good : Text.Valid str) (valid : Text.Valid word) (d : Descriptor) : Prop :=
  let st := StringBox.final good
  let ptr := StringBox.pointer good
  let key := HeapReplay.key valid
  ∃ r : Getter,
    Typed.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 ptr key) r) ∧
    Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 ptr key) r) ∧
    StringOwn.Derives cfg st cx ptr key r ∧ r.val = answer st.val (.attr d)

theorem StringBox.common (box : StringBox.Wrapper h str i t o) (valid : Text.Valid word)
    {d : Descriptor} (seen : o.own (.string word) = some d)
    (shared : StringOwn.Shared cfg (StringBox.final (StringBox.domain box).valid) cx
      (StringBox.pointer (StringBox.domain box).valid) (HeapReplay.key valid)) :
    StringBox.Common cfg cx (StringBox.domain box).valid valid d := by
  obtain ⟨r,typed,checked,fixed⟩ := shared
  have read := (StringBox.observed box valid).mp fixed
  rw [seen] at read
  exact ⟨r,typed,checked,fixed,read⟩

theorem StringBox.read_length (box : StringBox.Wrapper h str i t o)
    (cfg : Input) (cx : E .t_execution_ctx) (call : Calls TypedSetPrimitive.State) (n : Nat) :
    StringBox.Common cfg cx (StringBox.domain box).valid StringBox.name_valid (StringBox.length str) ∧
    Get call t i Assign.lengthKey (.object i) (n+1)
      (.normal (.primitive (.number (Number.ofNat str.length))),t) := by
  have made := StringBox.domain box
  have hit : o.own (.string StringBox.name) = some (StringBox.length str) := by
    rw [StringBox.modern box]; rfl
  refine ⟨StringBox.common box StringBox.name_valid hit ?_,box.length call n⟩
  rw [← StringBox.literal]
  exact StringBox.length_shared made.valid made.size cfg cx

theorem StringBox.read_unit (box : StringBox.Wrapper h str i t o)
    (cfg : Input) (cx : E .t_execution_ctx) (call : Calls TypedSetPrimitive.State) (n : Nat)
    {j : Nat} (inside : j < str.length) :
    let valid := (StringBox.domain box).valid
    (∃ r, StringOwn.Derives cfg (StringBox.final valid) cx (StringBox.pointer valid)
        (HeapReplay.key (NumberInput.valid j)) r ∧
      r.val = answer (StringBox.final valid).val (.attr (StringIndex.data str[j]))) ∧
    Get call t i (Assign.indexKey j) (.object i) (n+1)
      (.normal (.primitive (.text [str[j]])),t) ∧
    (StringBox.Common cfg cx valid (NumberInput.valid j) (StringIndex.data str[j]) ↔
      j < 2147483648) := by
  intro valid
  have made := StringBox.domain box
  have empty := StringIndex.base_separate made.size (some 70) j inside
  have layout := StringBox.layout valid made.size
  have hit : o.own (Assign.indexKey j) = some (StringIndex.data str[j]) := by
    rw [StringBox.modern box, StringIndex.own,empty]
    exact indexUnit _ (Nat.lt_of_lt_of_le inside made.size) inside
  have result := StringOwn.returns layout (NumberInput.valid j) cfg cx
  have reply := (StringBox.observed box (NumberInput.valid j)).mp result
  change o.own (.string (ByteIndex.digits j)) = _ at hit
  rw [hit] at reply
  refine ⟨⟨_,result,reply⟩,box.unit made.size call n inside,?_,?_⟩
  · rintro ⟨r,a,b,c,_⟩
    exact ((StringBox.agreement layout (NumberInput.valid j) empty cfg cx).mp
      ⟨r,a,b,c⟩).2 j inside rfl
  · exact fun small => StringBox.common box (NumberInput.valid j) hit
      (StringBox.short valid made.size cfg cx small)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringBox.domain
#print axioms JsProof.JSCert.Source.StringBox.modern
#print axioms JsProof.JSCert.Source.StringBox.observed
#print axioms JsProof.JSCert.Source.StringBox.common
#print axioms JsProof.JSCert.Source.StringBox.read_length
#print axioms JsProof.JSCert.Source.StringBox.read_unit
