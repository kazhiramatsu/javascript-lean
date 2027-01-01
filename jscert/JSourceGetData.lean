import JSourceCopyFile
import JSourceFields

/-! Projection of a present data descriptor through the port's
    attribute coercions, getter reply and normal result builders. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}

def DataGet.own (st : E .t_state) (d : Descriptor) :=
  F.ret_2 st (F.full_descriptor_some_1 (HeapReplay.attribute d))

def DataGet.value (v : Objects.Value) (w e f : Bool) :=
  F.attributes_data_value_1 (Field.data v w e f)

def DataGet.result (st : E .t_state) (v : Objects.Value) (w e f : Bool) :=
  F.out_ter_2 st (F.res_normal_1 (F.resvalue_value_1 (DataGet.value v w e f)))

theorem DataGet.repack (v : Objects.Value) (w e f : Bool) :
    F.attributes_data_of_1 (Field.data v w e f) = HeapReplay.attribute (.data v w e f) :=
  Subtype.ext (Field.attr_val (.data v w e f))

theorem DataGet.read (v : Objects.Value) (w e f : Bool) :
    (DataGet.value v w e f).val = .val v := by
  change op {} "attributes_data_value" [.attr (.data v w e f)] = _
  exact compute_eq r103 (single_ok (by simp [T.ok])) rfl

theorem DataGet.dret (ok : st.val.ok = true) (v : Objects.Value) (w e f : Bool) :
    F.dret_2 st (F.full_descriptor_some_1 (F.attributes_data_of_1 (Field.data v w e f))) =
      DataGet.own st (.data v w e f) := by
  rw [DataGet.repack]
  apply Subtype.ext
  rw [DataGet.own,StringOwn.emitted ok]
  let d := Descriptor.data v w e f
  change op {} "dret" [st.val,op {} "full_descriptor_some" [.attr d]] = _
  have safe : (T.attr d).ok = true := by simp [T.ok]
  rw [compute_eq (v:=.attr d) r287 (single_ok safe) rfl]
  exact compute_eq r175 (both_ok ok safe) rfl

theorem DataGet.normal (ok : st.val.ok = true) (v : Objects.Value) (w e f : Bool) :
    (DataGet.result st v w e f).val = normalOut st.val (.val v) := by
  have value : (T.val v).ok = true := by simp [T.ok]
  have endOk : (Concrete.result "normal" (.val v)).ok = true := by
    simp [Concrete.result,atom,emptyLab,T.ok,Concrete.asVal]
  change op {} "out_ter" [st.val,op {} "res_normal" [op {} "resvalue_value"
    [(DataGet.value v w e f).val]]] = _
  rw [DataGet.read,
    compute_eq (v:=.val v) r485 (single_ok value) rfl,
    compute_eq (v:=Concrete.result "normal" (.val v)) r472 (single_ok value) rfl]
  exact compute_eq r379 (both_ok ok endOk) rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.DataGet.repack
#print axioms JsProof.JSCert.Source.DataGet.read
#print axioms JsProof.JSCert.Source.DataGet.dret
#print axioms JsProof.JSCert.Source.DataGet.normal
