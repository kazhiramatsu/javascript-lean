import JSourceGetterFinish

/-! The accessor step commutes with an arbitrary finite prototype
    search. Both ES5 relations use the same execution of the selected
    call. The inverse direction concerns the repaired relation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}



theorem Accessor.both (path : Inherited.Path st word l (some (.accessor g setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (child : Accessor.Next (DataGet.Both cfg) st cx (F.value_object_1 l) g out) :
    DataGet.Both cfg (.expr st cx (F.spec_object_get_2 l key) out) := by
  have prop := path.produce valid name cfg cx
  have tail : DataGet.Both cfg (.expr st cx (F.spec_object_get_2_2 l
      (Inherited.reply st (some (.accessor g setter e f)))) out) := by
    rw [← Accessor.dret path.valid.1]
    have next := Accessor.produce (setter:=setter) (e:=e) (f:=f) child
    exact ⟨.red_spec_object_get_2_accessor st st cx _ _ out next.reference,
      .red_spec_object_get_2_accessor st st cx _ _ out next.execution⟩
  constructor
  · refine .red_spec_object_get st cx l key _ _ (path.methods get).get ?_
    exact .red_spec_object_get_1_default st cx _ l key _ _ prop.reference tail.reference
  · refine .red_spec_object_get st cx l key _ _ (path.methods get).get ?_
    exact .red_spec_object_get_1_default st cx _ l key _ _ prop.execution tail.execution

theorem Accessor.iff (path : Inherited.Path st word l (some (.accessor g setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default") :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      Accessor.Next (Execution.Derives cfg) st cx (F.value_object_1 l) g out := by
  refine ⟨Accessor.recover path valid name get,?_⟩
  intro child
  have prop := path.produce valid name cfg cx
  refine .red_spec_object_get st cx l key _ _ (path.methods get).get ?_
  refine .red_spec_object_get_1_default st cx _ l key _ _ prop.execution ?_
  rw [← Accessor.dret path.valid.1]
  exact .red_spec_object_get_2_accessor st st cx _ _ out (Accessor.execution child)

theorem Accessor.unset (path : Inherited.Path st word l (some (.accessor none setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default") :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      out.val = normalOut st.val Concrete.undef := by
  rw [Accessor.iff path valid name get]
  change out = Accessor.noneOut st ↔ _
  have value : (Accessor.noneOut st).val = normalOut st.val Concrete.undef :=
    DataGet.undefined path.valid.1
  exact ⟨fun eq => eq ▸ value,fun eq => Subtype.ext (eq.trans value.symm)⟩

theorem Accessor.call (path : Inherited.Path st word l (some (.accessor (some i) setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default") :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) out) ↔
      Execution.Derives cfg (.expr st cx
        (F.spec_call_3 (Binder.address i) (F.value_object_1 l) F.nil_0) out) :=
  Accessor.iff path valid name get

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.both
#print axioms JsProof.JSCert.Source.Accessor.iff
#print axioms JsProof.JSCert.Source.Accessor.unset
#print axioms JsProof.JSCert.Source.Accessor.call
