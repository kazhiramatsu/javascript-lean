import JSourceRejectMake

/-! Invert each call and its return. The allocation site, error class,
    prototype and fresh location are forced even for arbitrary outputs. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open Typed.Invariant.Script.ErrorSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}


theorem TypeErrorBox.message_free (ptr : E .t_object_loc)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_build_error_1" [ptr.val,Concrete.undef]) :
    out = F.out_ter_2 st ptr := by
  cases at_spec_build_error_1 run code (quiet rfl) with
  | red_spec_build_error_1_no_msg _ _ l _ _ =>
    have h : l = ptr := Subtype.ext (pair_args (unwrap r541 code).2).1
    subst l
    rfl
  | red_spec_build_error_1_msg _ _ _ msg _ _ ne _ _ =>
    exact (ne (Subtype.ext ((pair_args (unwrap r541 code).2).2.trans
      TypeErrorBox.undefined.symm))).elim

theorem TypeErrorBox.only_built (ok : StateOK st.val) (whereAt : Allocation st.val n)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_build_error" [loc 38,Concrete.undef]) :
    out = TypeErrorBox.result ok whereAt := by
  cases at_spec_build_error run code (quiet rfl) with
  | red_spec_build_error _ _ obj proto msg ptr sink _ new alloc next =>
    obtain ⟨hp,hm⟩ := pair_args (unwrap r540 code).2
    have ep : proto = TypeErrorBox.proto := Subtype.ext (hp.trans TypeErrorBox.prototype.1.symm)
    have em : msg = TypeErrorBox.message := Subtype.ext (hm.trans TypeErrorBox.undefined.symm)
    subst proto msg obj
    have link := (congrArg Subtype.val alloc).trans (TypeErrorBox.allocated ok whereAt)
    obtain ⟨pl,sl⟩ := pair_args (unwrap r42 link).2
    have ptrEq : ptr = TypeErrorBox.pointer ok whereAt := Subtype.ext pl
    have sinkEq : sink = TypeErrorBox.after ok whereAt := Subtype.ext sl
    subst ptr sink
    apply TypeErrorBox.message_free _ next
    change op {} "spec_build_error_1" [Total.Heap.address n,TypeErrorBox.message.val] = _
    rw [TypeErrorBox.undefined]
    exact node_eq r541 (both_ok (by simp [Total.Heap.address,loc,T.ok])
      (by simp [Concrete.undef,T.ok]))

theorem TypeErrorBox.address_exact {x : T}
    (eq : Concrete.asVal x = Total.Heap.address n) : x = Total.Heap.address n := by
  cases x with
  | z _ => cases eq
  | _ => exact eq

theorem TypeErrorBox.read_pointer {s x : T}
    (eq : op {} "out_ter" [t,op {} "res_normal"
      [op {} "resvalue_value" [op {} "value_object" [x]]]] =
        normalOut s (Total.Heap.address n)) : t = s ∧ x = Total.Heap.address n := by
  obtain ⟨same,raw⟩ := read_normal eq
  have addr := TypeErrorBox.address_exact (n:=n) raw
  have clean : (op {} "resvalue_value" [op {} "value_object" [x]]).ok = true := by
    rw [addr]
    simp [Total.Heap.address,loc,T.ok]
  have inner := single_arg clean
  rw [compute_eq (v:=Concrete.asVal (op {} "value_object" [x])) r485 (single_ok inner) rfl] at addr
  have obj := TypeErrorBox.address_exact addr
  rw [ptr_node (single_arg inner)] at obj
  exact ⟨same,TypeErrorBox.address_exact obj⟩

theorem TypeErrorBox.only_thrown (ok : StateOK st.val) (whereAt : Allocation st.val n)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_error_1"
      [normalOut (TypeErrorBox.outHeap st n) (Total.Heap.address n)]) :
    out = TypeErrorBox.thrown ok whereAt := by
  cases at_spec_error_1 run code (quiet_normal rfl (TypeErrorBox.written ok whereAt).1
      (.value (TypeErrorBox.live ok whereAt))) with
  | red_spec_error_1 _ sink _ ptr =>
    obtain ⟨sl,pl⟩ := TypeErrorBox.read_pointer
      (t:=sink.val) (x:=ptr.val) (singleton (unwrap r719 code).2)
    have ptrEq : ptr = TypeErrorBox.pointer ok whereAt := Subtype.ext pl
    have sinkEq : sink = TypeErrorBox.after ok whereAt := Subtype.ext sl
    subst ptr sink
    rfl

theorem TypeErrorBox.iff (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    Execution.Derives cfg (.expr st cx (F.spec_error_1 F.native_error_type_0) out) ↔
      out = TypeErrorBox.thrown ok whereAt := by
  constructor
  · intro run
    have code : (F.spec_error_1 F.native_error_type_0).val =
        .node "spec_error" [TypeErrorBox.kind] := by
      change op {} "spec_error" [op {} "native_error_type" []] = _
      rw [node_eq (xs:=[]) r318 rfl]
      exact node_eq r718 (single_ok (atom_clean _))
    generalize F.spec_error_1 F.native_error_type_0 = expr at run code
    cases at_spec_error run code (quiet rfl) with
    | red_spec_error _ _ err built _ first next =>
      have h : err = F.native_error_type_0 := Subtype.ext
        ((singleton (unwrap r718 code).2).trans (node_eq (xs:=[]) r318 rfl).symm)
      subst err
      have exactResult : built = TypeErrorBox.result ok whereAt := by
        apply TypeErrorBox.only_built ok whereAt first
        change op {} "spec_build_error" [TypeErrorBox.proto.val,TypeErrorBox.message.val] = _
        rw [TypeErrorBox.prototype.1,TypeErrorBox.undefined]
        exact node_eq r540 (both_ok (by simp [loc,T.ok]) (by simp [Concrete.undef,T.ok]))
      subst built
      apply TypeErrorBox.only_thrown ok whereAt next
      change op {} "spec_error_1" [(TypeErrorBox.result ok whereAt).val] = _
      rw [TypeErrorBox.normal ok whereAt]
      exact node_eq r719 (single_ok (Outcome.clean (.terminated
        (TypeErrorBox.written ok whereAt).1 (.normal (.value (TypeErrorBox.live ok whereAt))))))
  · rintro rfl
    exact TypeErrorBox.raises ok whereAt

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.TypeErrorBox.message_free
#print axioms JsProof.JSCert.Source.TypeErrorBox.only_built
#print axioms JsProof.JSCert.Source.TypeErrorBox.address_exact
#print axioms JsProof.JSCert.Source.TypeErrorBox.read_pointer
#print axioms JsProof.JSCert.Source.TypeErrorBox.only_thrown
#print axioms JsProof.JSCert.Source.TypeErrorBox.iff
