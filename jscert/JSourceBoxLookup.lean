import JSourceBoxConvert

/-! Reuse the complete historical conversion and lookup proof at an
    arbitrary validated layout. In particular the negative result at
    2^31 does not depend on a missing prototype or length entry. -/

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

theorem StringBox.record (layout : StringOwn.Layout st l o c m str)
    (miss : o.own (.string word) = none) : Forced.Record st.val l.val str word := by
  refine ⟨layout.ready.state,layout.ready.pointer,?_,?_,o,?_,miss⟩
  · rw [layout.ready.found]; exact layout.method
  · rw [layout.ready.found]; exact layout.contents
  · rw [layout.ready.found]; rfl

theorem StringBox.report (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (miss : o.own (.string word) = none) {d : Option Descriptor}
    (issued : IndexReport.answer str word = some d) : StringReplay.LookupAt st l word d := by
  have mode : holds (F.object_method_4 F.object_get_own_prop__0 st l
      F.builtin_get_own_prop_string_0) := layout.ready.method
    (node_eq (xs := []) r343 rfl) (node_eq (xs := []) r133 rfl) layout.method
  have probe := (layout.ready.property_iff valid none).mpr miss
  by_cases change : StringReplay.different word = true
  · rw [IndexReport.answer,ite_eq_left change] at issued
    cases Option.some.inj issued
    exact StringReplay.absence_at valid change layout.ready.state mode probe
  obtain ⟨i,le,rfl⟩ := (NumberInput.unchanged word).mp (Bool.eq_false_iff.mpr change)
  have small : i < 2147483648 := by
    apply Nat.lt_of_le_of_ne le
    intro eq
    rw [(IndexReport.excluded _ _).mpr (by rw [eq];rfl)] at issued
    contradiction
  rw [IndexReport.within _ small] at issued
  have arithmetic := (NumberInput.arithmetic _).mpr small
  have checked := ByteIndex.replay layout.text small (Option.some.inj issued)
  have name : ByteIndex.spelling i = HeapReplay.key valid := Subtype.ext (ByteIndex.key arithmetic)
  have guard : holds (F.object_property_4 st l (ByteIndex.spelling i) F.None_0) := by
    rw [name]; exact probe
  intro cfg cx
  obtain ⟨raw,out,run⟩ := checked.lookup arithmetic cfg cx layout.ready.state mode guard
    (StringReplay.primitive layout.ready layout.text layout.contents)
  exact ⟨ByteIndex.spelling i,out,raw,run⟩

theorem StringBox.execution_iff (layout : StringOwn.Layout st l o c m str)
    (valid : Text.Valid word) (miss : o.own (.string word) = none) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 l (HeapReplay.key valid)) out) ↔
    ∃ d, IndexReport.answer str word = some d ∧ out.val = answer st.val (readDescriptor d) := by
  constructor
  · intro run
    exact Forced.classify (StringBox.record layout miss) run
      (node_eq r832 (both_ok layout.ready.pointer (text_clean _)))
  · rintro ⟨d,h,eq⟩
    obtain ⟨k,r,key,_,proof,reply⟩ := StringBox.report layout valid miss h cfg cx
    have input : k = HeapReplay.key valid := Subtype.ext key
    have result : r = out := Subtype.ext (reply.trans eq.symm)
    exact input ▸ result ▸ proof

theorem StringBox.agreement (layout : StringOwn.Layout st l o c m str) (valid : Text.Valid word)
    (miss : o.own (.string word) = none) (cfg : Input) (cx : E .t_execution_ctx) :
    StringOwn.Shared cfg st cx l (HeapReplay.key valid) ↔
    word ≠ decimalUnits ∧ ∀ i, i < str.length → word = ByteIndex.digits i → i < 2147483648 := by
  rw [← IndexReport.agreement str word layout.bound]
  have result (out : Getter) : StringOwn.Derives cfg st cx l (HeapReplay.key valid) out ↔
      out.val = answer st.val (readDescriptor (StringIndex.property str (.string word))) := by
    rw [StringOwn.iff layout valid,StringIndex.own,miss]
  constructor
  · rintro ⟨out,_,run,edited⟩
    obtain ⟨d,h,eq⟩ := (StringBox.execution_iff layout valid miss).mp run
    exact StringOwn.reply_inj (eq.symm.trans ((result _).mp edited)) ▸ h
  · intro issued
    obtain ⟨k,out,eq,original,guarded,seen⟩ := StringBox.report layout valid miss issued cfg cx
    have same : k = HeapReplay.key valid := Subtype.ext eq
    subst k
    exact ⟨out,original,guarded,(result _).mpr seen⟩

theorem StringBox.short (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (cfg : Input) (cx : E .t_execution_ctx) {i : Nat} (small : i < 2147483648) :
    StringOwn.Shared cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key (NumberInput.valid i)) := by
  have vacant : (StringIndex.base (some 70) str).own (.string (ByteIndex.digits i)) = none := by
    change (if Assign.indexKey i = Assign.lengthKey then some _ else none) = _
    exact ite_eq_right (Arrays.indexKey_not_length (Nat.lt_trans small (by decide)))
  exact (StringBox.agreement (StringBox.layout valid size) _ vacant cfg cx).mpr
    ((IndexReport.agreement _ _ size).mp (IndexReport.within _ small))

theorem StringBox.blocked (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (cfg : Input) (cx : E .t_execution_ctx) (out : Getter) :
    ¬ Execution.Derives cfg (.spec (StringBox.final valid) cx
      (F.spec_object_get_own_prop_2 (StringBox.pointer valid) boundaryKey) out) := by
  intro run
  have vacant : (StringIndex.base (some 70) str).own (.string decimalUnits) = none := rfl
  obtain ⟨d,h,_⟩ := (StringBox.execution_iff (StringBox.layout valid size)
    (NumberInput.valid 2147483648) vacant).mp run
  change IndexReport.answer str decimalUnits = some d at h
  rw [(IndexReport.excluded _ _).mpr rfl] at h
  contradiction

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringBox.record
#print axioms JsProof.JSCert.Source.StringBox.report
#print axioms JsProof.JSCert.Source.StringBox.execution_iff
#print axioms JsProof.JSCert.Source.StringBox.agreement
#print axioms JsProof.JSCert.Source.StringBox.short
#print axioms JsProof.JSCert.Source.StringBox.blocked
