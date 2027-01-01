import JSourceBoxTyped

/-! Whole-wrapper certificate. The two initial heaps, allocation IDs
    and prototype IDs may differ. Each construction and the subsequent
    observations use its own post-state throughout. -/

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

theorem StringBox.realize (h : Memory) (made : Created str) :
    ∃ i t o, TypedSetPrimitive.toObject h (.primitive (.text str)) = some (.normal i,t) ∧
      StringBox.Wrapper h str i t o := by
  have live := made.size
  have allowed : str.length ≤ 4294967295 ∧ str.all (fun u => u < 65536) :=
    ⟨live,(StringReplay.valid_iff _).mpr made.valid⟩
  have model : ∃ o, Assign.wrapper TypedSetPrimitive.prototype (.primitive (.text str)) = some o := by
    rw [Assign.wrapper,ite_eq_left allowed]
    exact ⟨_,rfl⟩
  obtain ⟨o,built⟩ := model
  have existsStep : ∃ i t, TypedSetPrimitive.toObject h (.primitive (.text str)) =
      some (.normal i,t) := by
    change ∃ i t, Assign.freshBox TypedSetPrimitive.prototype TypedSetPrimitive.remember h
      (.primitive (.text str)) = some (.normal i,t)
    rw [Assign.freshBox,built]
    exact ⟨_,_,rfl⟩
  obtain ⟨i,t,step⟩ := existsStep
  obtain ⟨a,proof⟩ := TypedSetPrimitive.boxed (by simp [TypedSetPrimitive.prototype]) step
  exact ⟨i,t,a,step,proof⟩

structure StringBox.Bridge (cfg : Input) (cx : E .t_execution_ctx) (str : Text)
    (h t : Memory) (i : ObjectId) (o : Object) : Prop where
  box : StringBox.Wrapper h str i t o
  converted : TypedSetPrimitive.toObject h (.primitive (.text str)) = some (.normal i,t)
  reference : Typed.Derives cfg (StringBox.coerce (StringBox.domain box).valid cx)
  execution : Execution.Derives cfg (StringBox.coerce (StringBox.domain box).valid cx)
  normal : (StringBox.reply (StringBox.domain box).valid).val =
    normalOut (StringBox.final (StringBox.domain box).valid).val (loc 65537)
  observations : ∀ word (ok : Text.Valid word) (out : Getter),
    StringOwn.Derives cfg (StringBox.final (StringBox.domain box).valid) cx
      (StringBox.pointer (StringBox.domain box).valid) (HeapReplay.key ok) out ↔
    out.val = answer (StringBox.final (StringBox.domain box).valid).val
      (readDescriptor (o.own (.string word)))
  length : StringBox.Common cfg cx (StringBox.domain box).valid StringBox.name_valid
    (StringBox.length str)
  characters : ∀ j (inside : j < str.length),
    StringBox.Common cfg cx (StringBox.domain box).valid (NumberInput.valid j)
      (StringIndex.data str[j]) ↔ j < 2147483648

theorem StringBox.bridge (cfg : Input) (cx : E .t_execution_ctx)
    (step : TypedSetPrimitive.toObject h (.primitive (.text str)) = some (.normal i,t))
    (box : StringBox.Wrapper h str i t o) : StringBox.Bridge cfg cx str h t i o := by
  have both := StringBox.converted cfg cx (StringBox.domain box).valid
  exact ⟨box,step,both.1,both.2,StringBox.returns _,fun _ valid _ => StringBox.observed box valid,
    (StringBox.read_length box cfg cx TypedSetPrimitive.hooks.call 0).1,
    fun _ hit => (StringBox.read_unit box cfg cx TypedSetPrimitive.hooks.call 0 hit).2.2⟩

theorem StringBox.complete (cfg : Input) (cx : E .t_execution_ctx) (str : Text) (h : Memory) :
    (∃ i t o, StringBox.Bridge cfg cx str h t i o) ↔
      Text.Valid str ∧ str.length ≤ Arrays.maxLength := by
  constructor
  · rintro ⟨_,_,_,cert⟩
    exact ⟨(StringBox.domain cert.box).valid,(StringBox.domain cert.box).size⟩
  · rintro ⟨good,size⟩
    obtain ⟨i,t,o,step,box⟩ := StringBox.realize h (IndexReport.ready good size)
    exact ⟨i,t,o,StringBox.bridge cfg cx step box⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringBox.realize
#print axioms JsProof.JSCert.Source.StringBox.bridge
#print axioms JsProof.JSCert.Source.StringBox.complete
