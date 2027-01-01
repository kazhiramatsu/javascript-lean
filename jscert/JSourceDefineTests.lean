import JSourceDefineSource
import JSourceReadTests

/-! The constructed controls exercise the source parser and both
    modes. They also distinguish the definition result from subsequent
    reads and show what the profile does with a read-only key. -/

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


theorem StringDefine.edge_source (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    StringDefine.Pass cfg cx false [] mode
      (script mode (ByteIndex.box ++ StringGet.shadowText)) :=
  (StringDefine.pass_iff cfg cx).mpr
    ((StringGet.pass_iff cfg cx).mp (StringGet.from_cut cfg cx (by decide +kernel) mode))

theorem StringDefine.edge_write (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let name := NumberInput.valid 2147483648
    let valid : Text.Valid [97,98] := (StringReplay.valid_iff _).mp rfl
    let ptr := StringBox.pointer valid
    let initial := StringBox.final valid
    let key := HeapReplay.key name
    let fail := StringDefine.throwing mode
    let v : Objects.Value := .primitive (.text [120])
    (∀ out, ¬ FreshDefine.Defines cfg initial cx ptr key v fail out) ∧
    ∃ st, StringDefine.Frame cfg cx mode StringGet.shadow.setup st ptr ∧
      (∀ out, StringDefine.Run cfg initial cx ptr key v fail out ↔
        out = F.out_ter_2 st F.true_0) ∧
      (∀ out, StringGet.Call cfg (.expr st cx (F.spec_object_get_2 ptr key) out) ↔
        out.val = normalOut st.val (units [120])) ∧
      (∀ call : Calls BoxedBrand.State,
        strictSet call (StringExotic.heap [97,98]) freshId (Assign.indexKey 2147483648) v
          (.object freshId) 3 = some (.normal v,StringGet.shadow.setup.after)) := by
  intro name valid ptr initial key fail v
  let heap := StringGet.allocate valid (by decide)
  have miss : (StringIndex.base (some 70) [97,98]).own (Assign.indexKey 2147483648) = none := by
    change (if Assign.indexKey 2147483648 = Assign.lengthKey then some (StringBox.length [97,98])
      else none) = none
    exact ite_eq_right (Arrays.indexKey_not_length (by decide))
  obtain ⟨_,st,l,f,_,get⟩ := StringGet.shadow_returns cfg cx
  have same : l = ptr := f.pointer
  subst l
  have frame := StringDefine.of_read mode f
  obtain ⟨_,absent,eq⟩ := StringDefine.update frame
    (word:=Restore.decimalUnits) (x:=.text [120]) rfl
  refine ⟨fun _ => StringDefine.stuck heap miss (StringDefine.clean mode),st,frame,
    fun _ => ?_,get,fun call => ?_⟩
  · rw [StringDefine.run_iff heap rfl name (StringDefine.clean mode) absent]
    have update : st = heap.layout.ready.put name (.fresh v) := eq
    rw [update]
  · exact (StringDefine.set_all frame (word:=Restore.decimalUnits) (x:=.text [120]) rfl call).2.1

theorem StringDefine.control (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let body := "\nv['0']='x';assert.sameValue(v[0],'x');"
    ∃ program, StringGet.parseCut ByteIndex.box body = some program ∧
      ¬ StringDefine.Verified cfg cx mode false program := by
  intro body
  let p : StringExotic.Program :=
    ⟨⟨true,[97,98],some ([48],.text [120])⟩,
      [.same (.literal (.number (Number.ofNat 0))) (.text [120])]⟩
  have parsed : StringGet.parseCut ByteIndex.box body = some p := by rfl'
  refine ⟨p,parsed,?_⟩
  rw [StringDefine.verified_iff,←StringGet.parsed_iff (powers:=[]) cfg cx parsed rfl]
  decide +kernel

theorem StringDefine.bad_utf16 (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    ¬ ∃ st l, StringDefine.Frame cfg cx mode
      ⟨true,[],some ([65536],.text [120])⟩ st l := by
  rintro ⟨st,l,f⟩
  have valid := (StringDefine.ready f).2 [65536] (.text [120]) rfl
  cases (StringReplay.valid_iff [65536]).mpr valid

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringDefine.edge_source
#print axioms JsProof.JSCert.Source.StringDefine.edge_write
#print axioms JsProof.JSCert.Source.StringDefine.control
#print axioms JsProof.JSCert.Source.StringDefine.bad_utf16
