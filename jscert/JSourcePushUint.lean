import JSourcePushPrimitive

/-! Invert ToUint32 completely for a primitive and preserve the store returned by the getter. -/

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

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

variable {p : E .t_prim} {d : Values.Datum}

def Push.uint (p : E .t_prim) := F.JsNumber_to_uint32_1 (F.convert_prim_to_number_1 p)

theorem Push.uint_value (raw : p.val = .val (.primitive d)) :
    (Push.uint p).val = .z (truncated (toNum d) % 4294967296) := by
  change op {} "JsNumber.to_uint32" [(F.convert_prim_to_number_1 p).val] = _
  rw [Push.cast_value raw]
  exact compute_eq r65 (single_ok (by simp [num,T.ok])) rfl

theorem Push.uint_end (ok : StateOK st.val) (raw : p.val = .val (.primitive d)) :
    Execution.Derives cfg (.spec st cx
      (F.spec_to_uint32_1_1 (F.out_ter_2 st (F.convert_prim_to_number_1 p))) ans) ↔
      ans = F.ret_2 st (Push.uint p) := by
  constructor
  · intro run
    let term := F.spec_to_uint32_1_1 (F.out_ter_2 st (F.convert_prim_to_number_1 p))
    have shape : term.val =
        .node "spec_to_uint32_1" [normalOut st.val (num (toNum d))] := by
      change op {} _ [(F.out_ter_2 st (F.convert_prim_to_number_1 p)).val] = _
      rw [Push.primitive_result ok raw]
      exact node_eq r902 (single_ok (Outcome.clean (.terminated ok (.normal (.value
        (.primitive (.number _)))))))
    change Execution.Derives cfg (.spec st cx term ans) at run
    generalize term = abstractTerm at run shape
    cases at_spec_to_uint32_1 run shape (PropertyRef.quiet_result rfl) with
    | red_spec_to_uint32_1 _ t _ u =>
      have e := Forced.outputNumber (st := t) (u := u) (n := toNum d) (t := st.val)
        (singleton (unwrap r902 shape).2)
      rw [show t = st from Subtype.ext e.1,show u = F.convert_prim_to_number_1 p from
        Subtype.ext (e.2.trans (Push.cast_value raw).symm)]
      rfl
  rintro rfl
  exact .red_spec_to_uint32_1 _ _ _ _

theorem Push.uint32 (ok : StateOK st.val) (raw : p.val = .val (.primitive d)) :
    Execution.Derives cfg (.spec st cx (F.spec_to_uint32_1 (F.value_prim_1 p)) ans) ↔
      ans = F.ret_2 st (Push.uint p) := by
  constructor
  · intro run
    have code : (F.spec_to_uint32_1 (F.value_prim_1 p)).val =
        .node "spec_to_uint32" [.val (.primitive d)] := by
      change op {} _ [op {} "value_prim" [p.val]] = _
      rw [raw,compute_eq (v := .val (.primitive d)) r1016 (single_ok (by simp [T.ok])) rfl]
      exact node_eq r901 (single_ok (by simp [T.ok]))
    generalize F.spec_to_uint32_1 (F.value_prim_1 p) = term at code run
    cases at_spec_to_uint32 run code (Script.Global.quiet rfl) with
    | red_spec_to_uint32 _ _ val ret _ cast next =>
      have eq : val = F.value_prim_1 p := by
        apply Subtype.ext
        rw [singleton (unwrap r901 code).2]
        change _ = op {} "value_prim" [p.val]
        rw [raw]
        exact (compute_eq r1016 (single_ok (by simp [T.ok])) rfl).symm
      rw [eq] at cast
      rw [show ret = F.out_ter_2 st (F.convert_prim_to_number_1 p) from
        Subtype.ext (((Push.primitive ok raw).mp cast).trans (Push.primitive_result ok raw).symm)] at next
      exact (Push.uint_end ok raw).mp next
  intro eq
  exact .red_spec_to_uint32 _ _ _ _ _ (.red_spec_to_number_prim _ _ _ _ rfl)
    ((Push.uint_end ok raw).mpr eq)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.uint_value
#print axioms JsProof.JSCert.Source.Push.uint_end
#print axioms JsProof.JSCert.Source.Push.uint32
