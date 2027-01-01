import JSourceReadBoundary

/-! Controls exercise shadowing, a surrogate as the assigned name,
    a primitive wrapper, the length field, and bad expected answers. -/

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

def StringGet.shadowText := "\nv['2147483648']='x';assert.sameValue(v['2147483648'],'x');"

def StringGet.shadow : StringExotic.Program :=
  ⟨⟨true,[97,98],some (Restore.decimalUnits,.text [120])⟩,
    [.same (.literal (.text Restore.decimalUnits)) (.text [120])]⟩

theorem StringGet.shadow_parse :
    StringGet.parseCut ByteIndex.box StringGet.shadowText = some StringGet.shadow := by rfl'

theorem StringGet.shadow_returns (cfg : Input) (cx : E .t_execution_ctx) :
    StringGet.Verified cfg cx false StringGet.shadow ∧
    ∃ st l, StringGet.Frame cfg cx StringGet.shadow.setup st l ∧
      StringGet.Unchanged cfg st cx l (NumberInput.valid 2147483648) ∧
      ∀ out, StringGet.Call cfg (.expr st cx
        (F.spec_object_get_2 l (HeapReplay.key (NumberInput.valid 2147483648))) out) ↔
        out.val = normalOut st.val (units [120]) := by
  have verified : StringGet.Verified cfg cx false StringGet.shadow :=
    (StringGet.parsed_iff (powers := []) cfg cx StringGet.shadow_parse rfl).mp (by decide +kernel)
  refine ⟨verified,?_⟩
  obtain ⟨st,l,f,_⟩ := StringGet.at_index verified
  have found : (StringGet.table StringGet.shadow.setup).own (Assign.indexKey 2147483648) =
      some (.fresh (.primitive (.text [120]))) := Object.own_put _ _ _
  refine ⟨st,l,f,(StringGet.unchanged_iff f.heap _).mpr ?_,fun out => ?_⟩
  · intro miss
    cases found.symm.trans miss
  · apply StringGet.iff f.heap (NumberInput.valid 2147483648)
      (d := some (.fresh (.primitive (.text [120])))) _ (fun eq => nomatch eq)
      (v := .primitive (.text [120])) .data
    change StringIndex.own _ _ (Assign.indexKey 2147483648) = _
    rw [StringIndex.own,found]

theorem StringGet.surrogate (cfg : Input) (cx : E .t_execution_ctx) :
    ∀ mode, StringGet.Pass cfg cx false [] mode (script mode
      (ByteIndex.box ++ "\nv['\\uDE00']=3;assert.sameValue(v['\\uDE00'],3);")) :=
  StringGet.from_cut cfg cx (by decide +kernel)

theorem StringGet.primitive (cfg : Input) (cx : E .t_execution_ctx) :
    ∀ mode, StringGet.Pass cfg cx false [] mode (script mode
      ("var v=String('a\\uDE00');" ++ "\nassert.sameValue(v.length,2);assert.sameValue(v[1],'\\uDE00');")) :=
  StringGet.from_cut cfg cx (by decide +kernel)

theorem StringGet.descriptor (cfg : Input) (cx : E .t_execution_ctx) :
    ∀ mode, StringGet.Pass cfg cx true [] mode (script mode
      (ByteIndex.box ++ "\nverifyProperty(v,'0',{writable:false,enumerable:true,configurable:false});")) :=
  StringGet.from_cut cfg cx (by decide +kernel)

theorem StringGet.bad_value (cfg : Input) (cx : E .t_execution_ctx) :
    let rhs := "\nassert.sameValue(v['2147483648'],'x');"
    ∃ program, StringGet.parseCut ByteIndex.box rhs = some program ∧
      ¬StringGet.Verified cfg cx false program := by
  intro rhs
  let program : StringExotic.Program := ⟨⟨true,[97,98],none⟩,
    [.same (.literal (.text Restore.decimalUnits)) (.text [120])]⟩
  refine ⟨program,by rfl',fun ok => ?_⟩
  have bad : StringExotic.check false program = false := by decide +kernel
  cases bad.symm.trans (StringGet.verified_iff.mpr ((StringGet.verified cfg cx).mp ok).1)

theorem StringGet.bad_write : ByteIndex.checkCut false [] ByteIndex.box
    "\nv['0']='x';assert.sameValue(v[0],'x');" = some false := by decide +kernel

theorem StringGet.bad_descriptor : ByteIndex.checkCut true [] ByteIndex.box
    "\nverifyProperty(v,'length',{writable:false,enumerable:true,configurable:false});" =
      some false := by decide +kernel

theorem StringGet.bad_helper : ByteIndex.checkCut true [] ByteIndex.box StringGet.edgeText =
    some false := by decide +kernel

theorem StringGet.bad_power : ByteIndex.checkCut false [] ByteIndex.box
    "\nassert.sameValue(v[Math.pow(2,1)-1],'b');" = some false := by decide +kernel

theorem StringGet.bad_lexeme : ByteIndex.checkCut false [] ByteIndex.box
    "\nv['\\u{110000}']=1;assert.sameValue(v['k'],1);" = none := by decide +kernel

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.shadow_parse
#print axioms JsProof.JSCert.Source.StringGet.shadow_returns
#print axioms JsProof.JSCert.Source.StringGet.surrogate
#print axioms JsProof.JSCert.Source.StringGet.primitive
#print axioms JsProof.JSCert.Source.StringGet.descriptor
#print axioms JsProof.JSCert.Source.StringGet.bad_value
#print axioms JsProof.JSCert.Source.StringGet.bad_write
#print axioms JsProof.JSCert.Source.StringGet.bad_descriptor
#print axioms JsProof.JSCert.Source.StringGet.bad_helper
#print axioms JsProof.JSCert.Source.StringGet.bad_power
#print axioms JsProof.JSCert.Source.StringGet.bad_lexeme
