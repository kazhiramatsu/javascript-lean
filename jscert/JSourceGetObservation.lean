import JSourceGetProperty

/-! The expression judgment returns the field value normally and
    preserves the exact input state. The two derivations share one
    concrete request, property reply and result. -/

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

def DataGet.Read (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (word : Text) (d : Option Descriptor) (v : Objects.Value) : Prop :=
  ∃ (key : E .t_string) (out : E (.reply .t_full_descriptor)) (result : E .t_out),
    key.val = units word ∧
    DataGet.Both cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) out) ∧
    DataGet.Both cfg (.spec st cx (F.spec_object_get_prop_2 l key) out) ∧
    DataGet.Both cfg (.expr st cx (F.spec_object_get_2 l key) result) ∧
    out.val = answer st.val (Restore.readDescriptor d) ∧ result.val = normalOut st.val (.val v)

theorem DataGet.present (methods : DataGet.Methods st l)
    (name : key.val = units word) {r : E (.reply .t_full_descriptor)}
    (issued : DataGet.Both cfg (.spec st cx (F.spec_object_get_own_prop_2 l key) r))
    (eq : r.val = answer st.val (.attr (.data v w e f))) :
    DataGet.Read cfg st cx l word (some (.data v w e f)) v := by
  have own := DataGet.convert methods.clean issued eq
  have property := DataGet.property methods own
  exact ⟨key,_,_,name,own,property,DataGet.access methods property,
    StringOwn.emitted methods.clean _,DataGet.normal methods.clean v w e f⟩

theorem DataGet.string (ready : HeapReplay.Ready st l o c (StringReplay.methods str)) :
    DataGet.Methods st l :=
  DataGet.methods ready rfl rfl

theorem DataGet.from_own (ready : HeapReplay.Ready st l o c (StringReplay.methods str))
    (own : StringReplay.LookupAt st l word (some (.data v w e f)))
    (cfg : Input) (cx : E .t_execution_ctx) :
    DataGet.Read cfg st cx l word (some (.data v w e f)) v := by
  obtain ⟨key,out,name,ref,exec,eq⟩ := own cfg cx
  exact DataGet.present (DataGet.string ready) name ⟨ref,exec⟩ eq

theorem DataGet.fresh_write (valid : Text.Valid str) (good : Text.Valid word)
    (v : Objects.Value) (w e f : Bool) (cfg : Input) (cx : E .t_execution_ctx) :
    let d := Descriptor.data v w e f
    DataGet.Read cfg (StringReplay.written valid good d) cx (ByteIndex.location str valid)
      word (some d) v := by
  intro d
  exact DataGet.from_own ((StringReplay.ready str valid).afterPut good d)
    (StringReplay.read_after_write valid good d) cfg cx

theorem DataGet.from_common (good : Text.Valid str) (valid : Text.Valid word)
    (same : StringBox.Common cfg cx good valid (.data v w e f)) :
    DataGet.Read cfg (StringBox.final good) cx (StringBox.pointer good)
      word (some (.data v w e f)) v := by
  obtain ⟨r,ref,exec,_,eq⟩ := same
  exact DataGet.present (DataGet.string (StringBox.after good))
    (key:=HeapReplay.key valid) rfl ⟨ref,exec⟩ eq

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.DataGet.present
#print axioms JsProof.JSCert.Source.DataGet.string
#print axioms JsProof.JSCert.Source.DataGet.from_own
#print axioms JsProof.JSCert.Source.DataGet.fresh_write
#print axioms JsProof.JSCert.Source.DataGet.from_common
