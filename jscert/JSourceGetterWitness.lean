import JSourceGetterFound

/-! Construct the same call in the imported JSCert relation and in
    the restricted executable judgment. The constructor proof reads
    the actual call slot in the incoming heap. -/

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


theorem Accessor.invoke {builtin : E .t_prealloc}
    (path : Inherited.Path st word l (some (.accessor (some i) setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (good : builtin.val.ok = true)
    (field : slot (getObj st.val (loc i)) "object_call_" =
      present (.node "call_prealloc" [builtin.val]))
    (body : DataGet.Both cfg (.expr st cx
      (F.spec_call_prealloc_3 builtin (F.value_object_1 l) F.nil_0) out)) :
    DataGet.Both cfg (.expr st cx (F.spec_object_get_2 l key) out) := by
  refine Accessor.both path valid name get ?_
  have guard : holds (F.object_method_4 F.object_call__0 st (Binder.address i)
      (F.Some_1 (F.call_prealloc_1 builtin))) := by
    rw [Accessor.method path.valid.1 (by simp [Binder.address,loc,T.ok]),Accessor.impl good]
    exact ⟨by simp [T.ok,good],field⟩
  exact ⟨.red_spec_call st cx _ _ _ _ _ guard
      (.red_spec_call_1_prealloc st cx _ _ _ _ _ body.reference),
    .red_spec_call st cx _ _ _ _ _ guard
      (.red_spec_call_1_prealloc st cx _ _ _ _ _ body.execution)⟩

theorem Accessor.error_both {n : Nat} (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    DataGet.Both cfg (.expr st cx (F.spec_error_1 F.native_error_type_0)
      (TypeErrorBox.thrown ok whereAt)) := by
  refine ⟨?_,TypeErrorBox.raises ok whereAt⟩
  have built : Typed.Derives cfg (.expr st cx
      (F.spec_build_error_2 TypeErrorBox.proto TypeErrorBox.message)
      (TypeErrorBox.result ok whereAt)) :=
    .red_spec_build_error st cx TypeErrorBox.body TypeErrorBox.proto TypeErrorBox.message
      (TypeErrorBox.pointer ok whereAt) (TypeErrorBox.after ok whereAt) _ rfl
      (TypeErrorBox.link ok whereAt) (.red_spec_build_error_1_no_msg _ _ _ _ rfl)
  exact .red_spec_error st cx _ _ _ built
    (.red_spec_error_1 st (TypeErrorBox.after ok whereAt) cx (TypeErrorBox.pointer ok whereAt))

theorem Accessor.throw_both {n : Nat} (ok : StateOK st.val) (whereAt : Allocation st.val n)
    (path : Inherited.Path st word l (some (.accessor (some i) setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val l.val) "object_get_" = atom "builtin_get_default")
    (field : slot (getObj st.val (loc i)) "object_call_" =
      present (.node "call_prealloc" [loc 73])) :
    DataGet.Both cfg (.expr st cx (F.spec_object_get_2 l key)
      (TypeErrorBox.thrown ok whereAt)) := by
  rw [← thrower_identity] at field
  have body := Accessor.error_both (cfg := cfg) (cx := cx) ok whereAt
  refine Accessor.invoke path valid name get ?_ field ?_
  · rw [thrower_identity]
    simp [loc,T.ok]
  · exact ⟨.red_spec_call_throw_type_error _ _ _ _ _ body.reference,
      .red_spec_call_throw_type_error _ _ _ _ _ body.execution⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.invoke
#print axioms JsProof.JSCert.Source.Accessor.error_both
#print axioms JsProof.JSCert.Source.Accessor.throw_both
