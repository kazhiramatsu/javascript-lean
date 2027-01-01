import JSourceStringBox

/-! Eliminate the heap premises of ByteIndex.Corresponds.lookup on the
newly allocated input. The allocation result supplies both the actual
location and the store from which the three premises follow. -/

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

variable (s : Text) (ok : Text.Valid s)
def ByteIndex.location : E .t_object_loc := ⟨loc 65537,.first (ByteIndex.stored s ok)⟩

theorem ByteIndex.property_method :
    holds (F.object_method_4 F.object_get_own_prop__0 (ByteIndex.state s ok)
      (ByteIndex.location s ok) F.builtin_get_own_prop_string_0) := by
  have q : op {} "object_method" [atom "object_get_own_prop_",ByteIndex.store s,loc 65537,
      atom "builtin_get_own_prop_string"] =
      objTest (ByteIndex.store s) (loc 65537) "object_get_own_prop_"
        (atom "builtin_get_own_prop_string") := by
    have tag (k : String) : (atom k).ok = true := by simp [atom,T.ok]
    simp only [op,ByteIndex.clean,List.all_cons,List.all_nil,tag,
      show (loc 65537).ok = true by simp [loc,T.ok]]
    rfl
  change op {} "object_method" [atom "object_get_own_prop_",ByteIndex.store s,loc 65537,
    atom "builtin_get_own_prop_string"] = yes
  rw [q,objTest,ByteIndex.bound]
  exact congrArg flag ((T.beq_iff _ _).mpr rfl)

theorem ByteIndex.primitive_value :
    holds (F.object_prim_value_3 (ByteIndex.state s ok) (ByteIndex.location s ok)
      (ByteIndex.asString s ok)) := by
  have t : (F.value_prim_1 (F.prim_string_1 (ByteIndex.asString s ok))).val = units s := by
    change op {} "value_prim" [op {} "prim_string" [units s]] = _
    have p : Payload (units s) := payload_literal (.text _)
    rw [p.prim_string,p.value_prim]
  have q : op {} "object_prim_value" [ByteIndex.store s,loc 65537,units s] =
      objTest (ByteIndex.store s) (loc 65537) "object_prim_value_" (present (units s)) := by
    simp only [op,ByteIndex.clean,List.all_cons,List.all_nil,
      show (loc 65537).ok = true by simp [loc,T.ok],
      show (units s).ok = true by simp [units,T.ok]]
    rfl
  change op {} "object_prim_value" [ByteIndex.store s,loc 65537,
    (F.value_prim_1 (F.prim_string_1 (ByteIndex.asString s ok))).val] = yes
  rw [t,q,objTest,ByteIndex.bound]
  exact congrArg flag ((T.beq_iff _ _).mpr rfl)

set_option backward.match.sparseCases true in
theorem ByteIndex.ordinary_miss {k : E .t_string} {name : Text} (key : k.val = units name) :
    holds (F.object_property_4 (ByteIndex.state s ok) (ByteIndex.location s ok) k F.None_0) := by
  have q : op {} "object_property" [ByteIndex.store s,loc 65537,units name,absent] =
      (compute {} "object_property" [ByteIndex.store s,loc 65537,units name,absent]).getD
        (.fault "object_property") := by
    have cleanTag : absent.ok = true := by simp [absent,atom,T.ok]
    simp only [op,ByteIndex.clean,List.all_cons,List.all_nil,cleanTag,
      show (loc 65537).ok = true by simp [loc,T.ok],
      show (units name).ok = true by simp [units,T.ok]]
    rfl
  have h (st l : T) (u : Text) (x : T) :
      heapOps "object_property" [st,l,units u,x] =
        (match (getObj st l).atN 0 with
         | .obj o => some (flag (opt T.attr (o.own (.string u)) == x))
         | _ => some no) := by rfl
  change op {} "object_property" [ByteIndex.store s,loc 65537,k.val,absent] = yes
  rw [key,q,compute,h,ByteIndex.bound]
  rfl

theorem ByteIndex.Corresponds.allocated_lookup {u : Text} {i : Nat} {d : Option Descriptor}
    (h : ByteIndex.Corresponds u i d) (arith : ByteIndex.Arithmetic i)
    (cfg : Input) (cx : E .t_execution_ctx) :
    let st := ByteIndex.state u h.valid
    let obj := ByteIndex.location u h.valid
    (F.object_alloc_2 F.state_initial_0 (ByteIndex.boxed u h.valid)).val = pair obj.val st.val ∧
    ByteIndex.Returns cfg cx st obj i d :=
  ⟨ByteIndex.allocated u h.valid,
   h.lookup arith cfg cx (ByteIndex.clean u) (ByteIndex.property_method u h.valid)
     (ByteIndex.ordinary_miss u h.valid (ByteIndex.key arith)) (ByteIndex.primitive_value u h.valid)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.property_method
#print axioms JsProof.JSCert.Source.ByteIndex.primitive_value
#print axioms JsProof.JSCert.Source.ByteIndex.ordinary_miss
#print axioms JsProof.JSCert.Source.ByteIndex.Corresponds.allocated_lookup
