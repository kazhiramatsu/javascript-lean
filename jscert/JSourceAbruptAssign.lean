import JSourceAbruptSkip

/-! Resolve the target in the incoming state. The right side runs in
    the state left by the target and its complete outcome is preserved. -/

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

variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {entry : E .t_state} {a : E .t_resvalue}
  {lhs rhs : E .t_expr} {expr : E .t_ext_expr}

theorem Stops.before {k : Judgment → Prop}
    (left : Local.Target cfg entry cx lhs.val st a.val) (state : StateOK st.val)
    (right : Stops cfg st cx rhs raised) :
    ObjectRef.Before k cfg entry cx lhs rhs out ↔
      k (.expr st cx (F.expr_assign_4_2 a (abnormal .t_value raised)) out) := by
  have key : Normal st.val a.val := .reference left.reference
  constructor
  · rintro ⟨now,ref,value,read,fetched,last⟩
    have prior := left.response.force read rfl
    obtain ⟨same,slot⟩ := Shape.read_slot ref.property key state prior
    rw [show now = st from Subtype.ext same] at fetched last
    rw [(right.iff _).mp fetched,show ref = a from Subtype.ext slot] at last
    exact last
  · intro last
    exact ⟨st,a,_,(left.response.iff (e:=lhs) rfl).mpr
      (emit_normal state key),(right.iff _).mpr rfl,last⟩

theorem Stops.assignment (left : Local.Target cfg entry cx lhs.val st a.val)
    (state : StateOK st.val) (right : Stops cfg st cx rhs raised) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      out = raised := by
  rw [ObjectRef.first left state right.clean,Stops.before left state right]
  exact Stops.after right.jump (left.reference.clean state)

theorem Stops.assign_clean (l : lhs.val.ok = true) (r : rhs.val.ok = true) :
    (F.expr_assign_3 lhs F.None_0 rhs).val.ok = true := by
  rw [Local.assign_eq l r]
  simp [Local.assign,T.ok,l,r,absent,atom]

theorem Stops.assign (left : Local.Target cfg entry cx lhs.val st a.val)
    (state : StateOK st.val) (right : Stops cfg st cx rhs raised) :
    Stops cfg entry cx (F.expr_assign_3 lhs F.None_0 rhs) raised :=
  Stops.of_expression (Stops.assign_clean left.source.clean right.clean)
    right.jump (fun _ => Stops.assignment left state right)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Stops.before
#print axioms JsProof.JSCert.Source.Stops.assignment
#print axioms JsProof.JSCert.Source.Stops.assign_clean
#print axioms JsProof.JSCert.Source.Stops.assign
