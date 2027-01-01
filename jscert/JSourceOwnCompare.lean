import JSourceOwnIdeal

/-! Comparison of actual derivations. The source-compatible Typed and
    signed Execution judgments are kept intact. The repaired judgment
    contributes a third independent premise for the same observation. -/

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

theorem StringOwn.supported {k : E .t_string}
    (read : StringOwn.Derives cfg st cx l k out)
    (slotEq : slot (getObj st.val l.val) "object_prim_value_" = present (units str)) :
    Text.Valid str ∧ str.length ≤ Arrays.maxLength := by
  obtain ⟨table,cls,methods,payload,layout⟩ := read.1
  rw [layout.ready.found,layout.contents] at slotEq
  have eq : payload = str :=
    Datum.text.inj (Value.primitive.inj (T.val.inj (singleton (T.node.inj slotEq).2)))
  exact eq ▸ ⟨layout.text,layout.bound⟩

def StringOwn.Shared (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (k : E .t_string) : Prop :=
  ∃ out : Getter, Typed.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l k) out) ∧
    Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l k) out) ∧
    StringOwn.Derives cfg st cx l k out

theorem StringOwn.table (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    {d : Descriptor} (hit : o.own (.string word) = some d)
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringOwn.Shared cfg st cx l (HeapReplay.key valid) := by
  obtain ⟨k,out,eq,old,guarded,seen⟩ :=
    layout.ready.string_read layout.method valid hit cfg cx
  have raw : k = HeapReplay.key valid := Subtype.ext eq
  subst k
  refine ⟨out,old,guarded,(StringOwn.iff layout valid).mpr ?_⟩
  rw [StringIndex.own,hit]
  exact seen

theorem StringOwn.fresh (made : Created str) :
    StringOwn.Layout (ByteIndex.state str made.valid) (ByteIndex.location str made.valid)
      {} sampleClass.val (StringReplay.methods str) str :=
  ⟨StringReplay.ready str made.valid,rfl,rfl,made.valid,made.size⟩

theorem StringOwn.empty_iff (made : Created str) (valid : Text.Valid word) :
    StringOwn.Derives cfg (ByteIndex.state str made.valid) cx (ByteIndex.location str made.valid)
      (HeapReplay.key valid) out ↔
    out.val = answer (ByteIndex.store str)
      (readDescriptor (StringIndex.property str (.string word))) :=
  StringOwn.iff (StringOwn.fresh made) valid

theorem StringOwn.agreement (made : Created str) (valid : Text.Valid word)
    (cfg : Input) (cx : E .t_execution_ctx) :
    StringOwn.Shared cfg (ByteIndex.state str made.valid) cx (ByteIndex.location str made.valid)
      (HeapReplay.key valid) ↔
    word ≠ decimalUnits ∧ ∀ i, i < str.length → word = ByteIndex.digits i → i < 2147483648 := by
  constructor
  · rintro ⟨out,_,guarded,corrected⟩
    exact (Forced.modern made.valid valid made.size cfg cx).mp
      ⟨out,guarded,(StringOwn.empty_iff made valid).mp corrected⟩
  · intro same
    obtain ⟨k,out,eq,old,guarded,seen⟩ :=
      (IndexReport.lookup made.valid valid
        ((IndexReport.agreement str word made.size).mpr same)).paired cfg cx
    have raw : k = HeapReplay.key valid := Subtype.ext eq
    subst k
    exact ⟨out,old,guarded,(StringOwn.empty_iff made valid).mpr seen⟩

/-- This also covers addresses in the upper half when a character is
    present, and the former 2^31 dead end for every length. -/
theorem StringOwn.indexed {p : Setup} {i : Nat} (made : Created p.text)
    (small : i < Arrays.maxLength) (apart : ByteIndex.Unwritten p i)
    (cfg : Input) (cx : E .t_execution_ctx) :
    ByteIndex.Indexed p i (ByteIndex.element p.text i) ∧
    ∃ out, StringOwn.Derives cfg (ByteIndex.state p.text made.valid) cx
      (ByteIndex.location p.text made.valid) (HeapReplay.key (NumberInput.valid i)) out ∧
      out.val = answer (ByteIndex.store p.text)
        (readDescriptor (StringIndex.property p.text (Assign.indexKey i))) :=
  ⟨IndexReport.loose made small apart,_,StringOwn.returns (StringOwn.fresh made)
      (NumberInput.valid i) cfg cx,StringOwn.computed (StringOwn.fresh made)
      (NumberInput.valid i) cfg cx⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringOwn.supported
#print axioms JsProof.JSCert.Source.StringOwn.table
#print axioms JsProof.JSCert.Source.StringOwn.fresh
#print axioms JsProof.JSCert.Source.StringOwn.empty_iff
#print axioms JsProof.JSCert.Source.StringOwn.agreement
#print axioms JsProof.JSCert.Source.StringOwn.indexed
