import JSourcePushFinish
import JSourceBlockedConversions

/-! Primitive length conversion first yields the same store and the exact JSRef numeric value. -/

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

theorem Push.cast_value (raw : p.val = .val (.primitive d)) :
    (F.convert_prim_to_number_1 p).val = num (toNum d) := by
  change op {} "convert_prim_to_number" [p.val] = _
  rw [raw]
  exact compute_eq r152 (single_ok (by simp [T.ok])) rfl

theorem Push.primitive_result (ok : StateOK st.val) (raw : p.val = .val (.primitive d)) :
    (F.out_ter_2 st (F.convert_prim_to_number_1 p)).val = normalOut st.val (num (toNum d)) :=
  by
    refine Forced.emit (x := (F.prim_number_1 (F.convert_prim_to_number_1 p)).val) ok.clean ?_
    change op {} "prim_number" [(F.convert_prim_to_number_1 p).val] = _
    rw [Push.cast_value raw]
    exact compute_eq r439 (single_ok (by simp [num,T.ok])) rfl

theorem Push.primitive (ok : StateOK st.val) (raw : p.val = .val (.primitive d)) :
    Execution.Derives cfg (.expr st cx (F.spec_to_number_1 (F.value_prim_1 p)) out) ↔
      out.val = normalOut st.val (num (toNum d)) := by
  constructor
  · intro run
    have code : (F.spec_to_number_1 (F.value_prim_1 p)).val =
        .node "spec_to_number" [.val (.primitive d)] := by
      change op {} _ [op {} "value_prim" [p.val]] = _
      rw [raw,compute_eq (v := .val (.primitive d)) r1016 (single_ok (by simp [T.ok])) rfl]
      exact node_eq r891 (single_ok (by simp [T.ok]))
    generalize F.spec_to_number_1 (F.value_prim_1 p) = term at code run
    cases Script.StringSteps.at_spec_to_number run code (Script.Global.quiet rfl) with
    | red_spec_to_number_object _ _ ptr _ _ _ _ =>
      exact False.elim (Forced.not_pointer (p := ptr) (d := d) (singleton (unwrap r891 code).2))
    | red_spec_to_number_prim _ _ prim u val =>
      rw [val]
      exact Push.primitive_result ok
        (Forced.primitive (p := prim) (d := d) (singleton (unwrap r891 code).2))
  intro eq
  rw [show out = F.out_ter_2 st (F.convert_prim_to_number_1 p) from
    Subtype.ext (eq.trans (Push.primitive_result ok raw).symm)]
  exact .red_spec_to_number_prim _ _ _ _ rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.cast_value
#print axioms JsProof.JSCert.Source.Push.primitive_result
#print axioms JsProof.JSCert.Source.Push.primitive
