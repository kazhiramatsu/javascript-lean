import JSourceRejectCompare

/-! Partition all in-bounds canonical decimal keys. Preserve the
    previous result in the overlap and exhibit each category of
    disagreement on the signed boundary and above. -/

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

variable {mode : Bool} {post : E .t_state}


variable {i : Nat}

theorem StringReject.distinct (heap : StringGet.Heap st l o str) (ok : post.val.ok = true) :
    F.out_ter_2 post F.true_0 ≠ StringReject.ending heap mode := by
  intro eq
  have clash := (FreshDefine.success ok).symm.trans (congrArg Subtype.val eq)
  cases mode with
  | false =>
    rw [StringReject.sloppy] at clash
    have value := congrArg (fun t => (t.atN 1).atN 1) clash
    change yes = no at value
    cases value
  | true =>
    rw [StringReject.strict] at clash
    have tag := congrArg (fun t => ((t.atN 1).atN 0).tag) clash
    change ("restype_normal" : String) = "restype_throw" at tag
    contradiction

theorem StringReject.length (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (v : Objects.Value) (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let st := StringBox.final valid
    let ptr := StringBox.pointer valid
    let key := HeapReplay.key StringBox.name_valid
    let fail := StringDefine.throwing mode
    let expected := StringReject.ending (StringGet.allocate valid size) mode
    (∀ out, FreshDefine.Defines cfg st cx ptr key v fail out ↔ out = expected) ∧
    (∀ out, StringDefine.Run cfg st cx ptr key v fail out ↔ out = expected) ∧
    (∀ call, StringReject.observed mode call str StringBox.name v expected.val st) :=
  ⟨fun _ => StringReject.define_previous (StringGet.allocate valid size) rfl StringBox.name_valid
      (old:=StringBox.length str) rfl rfl,
    fun _ => StringReject.define (StringGet.allocate valid size) rfl StringBox.name_valid
      (old:=StringBox.length str) rfl rfl,
    fun call => (StringReject.matching (word:=StringBox.name) (old:=StringBox.length str)
      valid size rfl call).mpr rfl⟩

theorem StringReject.index (valid : Text.Valid str) (size : str.length ≤ Arrays.maxLength)
    (inside : i < str.length) (v : Objects.Value) (cfg : Input) (cx : E .t_execution_ctx)
    (mode : Bool) :
    let heap := StringGet.allocate valid size
    let st := StringBox.final valid
    let ptr := StringBox.pointer valid
    let name := NumberInput.valid i
    let key := HeapReplay.key name
    let fail := StringDefine.throwing mode
    let expected := StringReject.ending heap mode
    (∀ out, StringDefine.Run cfg st cx ptr key v fail out ↔ out = expected) ∧
    (∀ call, StringReject.observed mode call str (ByteIndex.digits i) v expected.val st) ∧
    (i < 2147483648 → ∀ out, FreshDefine.Defines cfg st cx ptr key v fail out ↔ out = expected) ∧
    (i = 2147483648 → ∀ out, ¬ FreshDefine.Defines cfg st cx ptr key v fail out) ∧
    (2147483648 < i →
      let success := F.out_ter_2 (heap.layout.ready.put name (.fresh v)) F.true_0
      (∀ out, FreshDefine.Defines cfg st cx ptr key v fail out ↔ out = success) ∧
      success ≠ expected) := by
  intro heap st ptr name key fail expected
  have hit := StringDefine.index size inside
  have separate := StringIndex.base_separate size (some 70) i inside
  refine ⟨fun _ => StringReject.define heap rfl name rfl hit,
    fun call => (StringReject.matching valid size hit call).mpr rfl,?_,?_,?_⟩
  · intro small out
    have prior : UniqueGet.answerAt (StringIndex.base (some 70) str) str (ByteIndex.digits i) =
        some (some (StringIndex.data str[i])) := by
      rw [UniqueGet.answerAt]
      change (match (StringIndex.base (some 70) str).own (Assign.indexKey i) with
        | some d => some (some d)
        | none => IndexReport.answer str (ByteIndex.digits i)) = _
      rw [separate]
      exact (IndexReport.within str small).trans (congrArg some
        ((StringIndex.property_iff size).mpr ⟨i,inside,rfl,rfl⟩))
    exact StringReject.define_previous heap rfl name rfl prior
  · intro edge out
    subst i
    exact StringDefine.stuck heap separate (StringDefine.clean mode)
  · intro above
    exact ⟨(StringDefine.above (cfg:=cfg) (cx:=cx) (mode:=mode) valid size above inside v).1,
      StringReject.distinct heap (heap.layout.ready.afterPut name (.fresh v)).state⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.distinct
#print axioms JsProof.JSCert.Source.StringReject.length
#print axioms JsProof.JSCert.Source.StringReject.index
