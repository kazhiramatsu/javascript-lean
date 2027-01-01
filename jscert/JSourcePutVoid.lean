import JSourcePutSelect
import JSourceRejectClosed
import JPreservationPropertyPut

/-! The non-throwing Put continuation returns an empty completion.
    Its strict branch allocates exactly the same native TypeError as
    a rejected definition. -/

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

open Typed.Invariant.Script.PutSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}

variable {a : T} {mode w enum conf : Bool} {base : Objects.Value}
  {b : E .t_bool} {val : E .t_value} {own : Getter → Prop}
  {can : E .t_out → Prop}


def PutAttempt.last (ok : StateOK st.val) (slot : Allocation st.val n)
    (mode : Bool) : E .t_out :=
  if mode then TypeErrorBox.thrown ok slot else F.out_void_1 st

theorem PutAttempt.finish (ok : StateOK st.val) (slot : Allocation st.val n)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_error_or_void" [flag mode,atom "native_error_type"]) :
    out = PutAttempt.last ok slot mode := by
  have kind : F.native_error_type_0.val = atom "native_error_type" := node_eq (xs:=[]) r318 rfl
  cases at_spec_error_or_void run code (quiet rfl) with
  | red_spec_error_or_void_true _ _ err _ raised =>
    obtain ⟨bv,ev⟩ := pair_args (unwrap r721 code).2
    have error : err = F.native_error_type_0 := Subtype.ext (ev.trans kind.symm)
    have yes : true = mode := (Bits.flag_eq _ _).mp (Property.on.symm.trans bv)
    subst err mode
    exact (TypeErrorBox.iff ok slot).mp raised
  | red_spec_error_or_void_false =>
    have eq : false = mode := (Bits.flag_eq _ _).mp
      (false_bit.symm.trans (pair_args (unwrap r721 code).2).1)
    subst mode
    rfl

theorem PutAttempt.raise (ok : StateOK st.val) (slot : Allocation st.val n)
    (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    Execution.Derives cfg (.expr st cx (F.spec_error_or_void_2 (StringDefine.throwing mode)
      F.native_error_type_0) (PutAttempt.last ok slot mode)) := by
  cases mode with
  | false => exact .red_spec_error_or_void_false st cx F.native_error_type_0
  | true =>
    exact .red_spec_error_or_void_true st cx F.native_error_type_0 _
      (TypeErrorBox.raises ok slot)

theorem PutAttempt.false_test (ok : StateOK st.val) (slot : Allocation st.val n)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_2" [c,m,t,a,flag mode,normalOut st.val no]) :
    out = PutAttempt.last ok slot mode := by
  have bit : Normal st.val no := .value (.primitive (.boolean false))
  cases Property.at_spec_object_put_2 run code (quiet_normal rfl ok bit) with
  | red_spec_object_put_2_false _ post _ _ _ _ _ strict _ next =>
    obtain ⟨_,_,_,_,bv,rv⟩ := six (unwrap r846 code).2
    have same : post = st := Subtype.ext (Branch.read_bool (b:=false) rv).1
    subst post
    apply PutAttempt.finish ok slot next
    change op {} "spec_error_or_void" [strict.val,F.native_error_type_0.val] = _
    have kind : F.native_error_type_0.val = atom "native_error_type" := node_eq (xs:=[]) r318 rfl
    rw [bv,kind]
    exact node_eq r721 (by simp [flag,atom_clean,T.ok])
  | red_spec_object_put_2_true =>
    have rv := (six (unwrap r846 code).2).2.2.2.2.2
    have raw := Branch.read_bool_exact (Branch.read_bool (b:=false) rv).2
    change op {} "value_prim" [op {} "prim_bool" [F.true_0.val]] = _ at raw
    rw [Property.on,show yes = flag true from rfl,Branch.to_value] at raw
    cases raw

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.PutAttempt.finish
#print axioms JsProof.JSCert.Source.PutAttempt.raise
#print axioms JsProof.JSCert.Source.PutAttempt.false_test
