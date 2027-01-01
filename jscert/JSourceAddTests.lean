import JSourceAddSource
import JSourceReadTests

/-! Two parsed snippets exercise fresh writes in each mode. The
    earlier route succeeds for the short key and gets stuck at
    2^31. A separate test excludes writing an in-range unit by
    the fresh descriptor path. -/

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


theorem StringAdd.edge_source (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    StringAdd.Pass cfg cx false [] mode
      (script mode (ByteIndex.box ++ StringGet.shadowText)) :=
  (StringAdd.pass_iff cfg cx).mpr
    ((StringGet.pass_iff cfg cx).mp (StringGet.from_cut cfg cx (by decide +kernel) mode))

theorem StringAdd.edge_write (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let name := NumberInput.valid 2147483648
    let valid : Text.Valid [97,98] := (StringReplay.valid_iff _).mp rfl
    let initial := StringBox.final valid
    let key := HeapReplay.key name
    let x := Datum.text [120]
    ∃ post l, StringAdd.Frame cfg cx mode StringGet.shadow.setup post l ∧
      (∀ out, ¬ StringPut.Original cfg initial cx l key (.primitive x) mode out) ∧
      (∀ out, StringAdd.Run cfg initial cx l key x mode out ↔ out = F.out_void_1 post) ∧
      (∀ out, StringGet.Call cfg (.expr post cx (F.spec_object_get_2 l key) out) ↔
        out.val = normalOut post.val (units [120])) := by
  intro name valid initial key x
  obtain ⟨_,st,l,read,_⟩ := StringGet.shadow_returns cfg cx
  have frame := StringAdd.frame_iff.mpr (StringDefine.of_read mode read)
  obtain ⟨_,run,old,get,_⟩ := StringAdd.assignment frame (word:=Restore.decimalUnits) (x:=x) rfl
  exact ⟨st,l,frame,fun out h => ((old out).mp h).1 rfl,run,get⟩

set_option exponentiation.threshold 1024 in
theorem StringAdd.ordinary_write (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    let body := "\nv['3']='x';assert.sameValue(v[3],'x');"
    let valid : Text.Valid [97,98] := (StringReplay.valid_iff _).mp rfl
    let initial := StringBox.final valid
    let key := HeapReplay.key (NumberInput.valid 3)
    let x := Datum.text [120]
    ∃ program post l, StringGet.parseCut ByteIndex.box body = some program ∧
      StringAdd.Verified cfg cx mode false program ∧ StringAdd.Frame cfg cx mode program.setup post l ∧
      (∀ out, StringPut.Original cfg initial cx l key (.primitive x) mode out ↔
        out = F.out_void_1 post) ∧
      (∀ out, StringAdd.Run cfg initial cx l key x mode out ↔ out = F.out_void_1 post) ∧
      (∀ out, StringGet.Call cfg (.expr post cx (F.spec_object_get_2 l key) out) ↔
        out.val = normalOut post.val (units [120])) := by
  intro body valid initial key x
  let program : StringExotic.Program :=
    ⟨⟨true,[97,98],some ([51],x)⟩,
      [.same (.literal (.number (Number.ofNat 3))) x]⟩
  have parsed : StringGet.parseCut ByteIndex.box body = some program := by rfl'
  have checked : StringGet.Verified cfg cx false program :=
    (StringGet.parsed_iff (powers:=[]) cfg cx parsed rfl).mp (by decide +kernel)
  have ok : StringAdd.Verified cfg cx mode false program :=
    StringAdd.verified_iff.mpr (StringDefine.verified_iff.mpr checked)
  obtain ⟨st,l,frame,_⟩ := ok.2.2
  obtain ⟨_,run,old,get,_⟩ := StringAdd.assignment frame (word:=[51]) (x:=x) rfl
  have diff : [51] ≠ Restore.decimalUnits := by decide
  exact ⟨program,st,l,parsed,ok,frame,fun out => (old out).trans (and_iff_right diff),run,get⟩

theorem StringAdd.reject_inside (valid : Text.Valid str)
    (size : str.length ≤ Arrays.maxLength) {i : Nat} (bound : i < str.length) :
    ¬ StringAdd.Run cfg (StringBox.final valid) cx (StringBox.pointer valid)
      (HeapReplay.key (NumberInput.valid i)) x mode out := by
  intro h
  have none := ((StringAdd.run_iff (StringGet.allocate valid size)
    rfl (NumberInput.valid i) (StringAdd.decimal i)).mp h).1
  rw [StringDefine.index size bound] at none
  contradiction

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringAdd.edge_source
#print axioms JsProof.JSCert.Source.StringAdd.edge_write
#print axioms JsProof.JSCert.Source.StringAdd.ordinary_write
#print axioms JsProof.JSCert.Source.StringAdd.reject_inside
