import JSourceGetterValue

/-! Use Object.prototype.valueOf as the getter. Its result is the
    original receiver, even when the descriptor is found further up
    the chain. The equality includes the complete unchanged state. -/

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


theorem Accessor.identity_call {n : Nat} (safe : st.val.ok = true)
    (field : slot (getObj st.val (loc i)) "object_call_" =
      present (.node "call_prealloc" [loc 66])) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_3 (Binder.address i) (WithStmt.boxed n) F.nil_0) out) ↔
      out = F.out_ter_2 st (WithStmt.pointer n) := by
  rw [← Accessor.value_identity] at field
  have good : F.prealloc_object_proto_value_of_0.val.ok = true := by
    rw [Accessor.value_identity]
    simp [loc,T.ok]
  have input : (WithStmt.boxed n).val.ok = true := by
    rw [WithStmt.boxed_value]
    exact WithStmt.pointer_clean _
  rw [Accessor.builtin_call safe (by simp [Binder.address,loc,T.ok]) input good field]
  exact Accessor.value_of

theorem Accessor.returns_this {n : Nat}
    (path : Inherited.Path st word (WithStmt.pointer n) (some (.accessor (some i) setter e f)))
    (valid : Text.Valid word) (name : key.val = units word)
    (get : slot (getObj st.val (Heap.address n)) "object_get_" = atom "builtin_get_default")
    (field : slot (getObj st.val (loc i)) "object_call_" =
      present (.node "call_prealloc" [loc 66])) :
    let request := F.spec_object_get_2 (WithStmt.pointer n) key
    let expected := F.out_ter_2 st (WithStmt.pointer n)
    DataGet.Both cfg (.expr st cx request expected) ∧
      (∀ output, Execution.Derives cfg (.expr st cx request output) ↔ output = expected) := by
  intro request expected
  constructor
  · rw [← Accessor.value_identity] at field
    refine Accessor.invoke path valid name get ?_ field (Accessor.value_both n)
    rw [Accessor.value_identity]
    simp [loc,T.ok]
  · intro output
    exact (Accessor.call path valid name get).trans (Accessor.identity_call path.valid.1 field)

def Accessor.reflector := Descriptor.accessor (some 66) none true true

theorem Accessor.reflector_live : LiveDescriptor initial Accessor.reflector :=
  ⟨⟨initial_state.builtin (by decide),_,Accessor.initial_value⟩,trivial⟩

def Accessor.reflected (valid : Text.Valid word) := Accessor.heap valid Accessor.reflector_live

theorem Accessor.reflector_call (valid : Text.Valid word) :
    slot (getObj (Accessor.reflected valid).val (loc 66)) "object_call_" =
      present (.node "call_prealloc" [loc 66]) := by
  rw [Accessor.reflected,Accessor.builtin _ _ (by decide)]
  exact Accessor.initial_value

theorem Accessor.reflector_raw (valid : Text.Valid word) :
    (F.out_ter_2 (Accessor.reflected valid) (WithStmt.pointer 2)).val =
      normalOut (Accessor.reflected valid).val (Heap.address 2) := by
  have ready := Accessor.child_ready valid Accessor.reflector_live
  have saved : IsObj (getObj (Accessor.reflected valid).val (Heap.address 2)) := by
    rw [Accessor.reflected,show getObj _ (Heap.address 2) = _ from ready.found]
    exact (Accessor.child_fresh valid Accessor.reflector_live).live
  change op {} "out_ter" [(Accessor.reflected valid).val,op {} "res_normal"
    [op {} "resvalue_value" [op {} "value_object" [Heap.address 2]]]] = _
  rw [ptr_node (WithStmt.pointer_clean _)]
  exact emit_value (Accessor.final valid Accessor.reflector_live).state (.object saved)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.identity_call
#print axioms JsProof.JSCert.Source.Accessor.returns_this
#print axioms JsProof.JSCert.Source.Accessor.reflector_live
#print axioms JsProof.JSCert.Source.Accessor.reflector_call
#print axioms JsProof.JSCert.Source.Accessor.reflector_raw
