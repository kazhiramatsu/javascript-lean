import JSourceReceiverAbort

/-! Invert the entire property-reference request, retaining both
    child judgments. No premise requires Get to finish normally or
    deterministically. The state used for each child is unchanged
    from the ES5 rule. -/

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
  {ans : E (.reply .t_value)} {ref : E .t_ref} {entry : E .t_state}

def Receiver.Deref (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (l : E .t_object_loc) (key : E .t_string) (ans : E (.reply .t_value)) : Prop :=
  ∃ result, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) result) ∧
    Execution.Derives cfg (.spec st cx (F.spec_get_value_ref_b_1_1 result) ans)

theorem Receiver.children (addr : l.val = loc i) (name : key.val = units word)
    (shape : req.val = .node "spec_get_value" [PropertyRef.raw i word strict])
    (run : Execution.Derives cfg (.spec st cx req ans)) :
    Receiver.Deref cfg st cx l key ans := by
  cases PropertyRef.Steps.at_spec_get_value run shape (Script.Global.quiet rfl) with
  | red_spec_ref_get_value_value _ _ val =>
    exact False.elim (PropertyRef.no_value (item := val) shape)
  | red_spec_ref_get_value_ref_a _ _ ref _ test _ =>
    exact False.elim (PropertyRef.resolved (PropertyRef.unrequest (r := ref) shape) test)
  | red_spec_ref_get_value_ref_b_has_primitive_base _ _ _ ref _ _ _ _ test _ _ =>
    exact False.elim (PropertyRef.nonprimitive (PropertyRef.unrequest (r := ref) shape) test)
  | red_spec_ref_get_value_ref_c _ _ _ ref _ _ env _ _ =>
    exact False.elim (PropertyRef.no_env (PropertyRef.unrequest (r := ref) shape) env)
  | red_spec_ref_get_value_ref_b_has_not_primitive_base ptr _ _ r out _ _ matchBase _ read tail =>
    have h := PropertyRef.unrequest (r := r) shape
    have samePtr : ptr = l := Subtype.ext ((PropertyRef.location h matchBase).trans addr.symm)
    have sameName : F.ref_name_1 r = key := Subtype.ext ((PropertyRef.key h).trans name.symm)
    rw [samePtr,sameName] at read
    exact ⟨out,read,tail⟩

theorem Receiver.deref (h : ref.val = PropertyRef.raw i word strict)
    (addr : l.val = loc i) (name : key.val = units word) :
    Execution.Derives cfg (.spec st cx (F.spec_get_value_1 ref) ans) ↔
      Receiver.Deref cfg st cx l key ans := by
  refine ⟨Receiver.children addr name (PropertyRef.request h),?_⟩
  rintro ⟨result,read,tail⟩
  have same : F.ref_name_1 ref = key := Subtype.ext ((PropertyRef.key h).trans name.symm)
  exact .red_spec_ref_get_value_ref_b_has_not_primitive_base l st cx ref _ _
    (PropertyRef.property h) (PropertyRef.base h addr) (PropertyRef.nonprimitive h)
    (by rw [same]; exact read) tail

theorem Receiver.forward (addr : l.val = loc i) (name : key.val = units word)
    (shape : req.val = .node "spec_expr_get_value_1" [normalOut st.val (PropertyRef.raw i word strict)])
    (run : Execution.Derives cfg (.spec entry cx req ans)) :
    Receiver.Deref cfg st cx l key ans := by
  cases PropertyRef.Steps.at_spec_expr_get_value_1 run shape (PropertyRef.quiet_result rfl) with
  | red_spec_expr_get_value_1 _ later _ item _ query =>
    obtain ⟨same,eq⟩ := PropertyRef.unref (m := later) (item := item) (singleton (unwrap r725 shape).2)
    subst later
    apply Receiver.children (strict := strict) addr name _ query
    change op {} "spec_get_value" [item.val] = _
    rw [eq]
    exact node_eq r762 (single_ok (PropertyRef.clean i word strict))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.children
#print axioms JsProof.JSCert.Source.Receiver.deref
#print axioms JsProof.JSCert.Source.Receiver.forward
