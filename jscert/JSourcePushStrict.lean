import JSourcePushReduce
import JSourcePutOrdinary
import JPreservationPropertyRead
import JPreservationPropertyFresh

/-! A strict write to a read-only own length has one result. Carry the exact allocated TypeError through the push continuation. -/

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

variable {base : Objects.Value} {en co w : Bool}

theorem Push.read_only (h : Property.Present st l F.lit27 (.data base false en co))
    (methods : Property.Methods st l) (slot : Allocation st.val j) (value : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l F.lit27 x F.throw_true_0) out) ↔
      out = TypeErrorBox.thrown h.state slot := by
  have code : (F.spec_object_put_4 l F.lit27 x F.throw_true_0).val =
      .node "spec_object_put" [l.val,F.lit27.val,x.val,flag true] := by
    change op {} _ [l.val,F.lit27.val,x.val,F.throw_true_0.val] = _
    rw [Property.throwing]
    exact node_eq r844 (Catch.four_ok h.pointer h.name value (by simp [yes,flag,T.ok]))
  rw [(PutAttempt.ordinary (val := x) h slot methods value true).iff code]
  exact ⟨Subtype.ext,congrArg Subtype.val⟩

theorem Push.read_own {p : E .t_prim} {d : Values.Datum}
    (h : Property.Present st l F.lit27 (.data (.primitive d) w en co))
    (methods : Property.Readable st l) (raw : p.val = .val (.primitive d)) :
    Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l F.lit27) out) ↔
      out = F.out_ter_2 st (F.value_prim_1 p) := by
  have value : (F.value_prim_1 p).val = .val (.primitive d) := by
    change op {} "value_prim" [p.val] = _
    rw [raw]
    exact compute_eq r1016 (single_ok (by simp [T.ok])) rfl
  rw [(h.get methods).iff (node_eq r828 (both_ok h.pointer h.name)),
    ← PropertyRef.out_eq h.state.clean value]
  exact ⟨Subtype.ext,congrArg Subtype.val⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.read_only
#print axioms JsProof.JSCert.Source.Push.read_own
