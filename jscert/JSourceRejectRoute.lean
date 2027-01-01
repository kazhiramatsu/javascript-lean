import JSourceRejectSelect
import JSourceDefineHistory

/-! The actual Reject continuation returns false on the same state
    or calls the TypeError constructor. The latter branch retains its
    complete error result, including any changes to the heap. -/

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

open Typed.Invariant.Script.DefineSteps

variable {expr : E .t_ext_expr} {strict : E .t_bool}

open Typed.Invariant.Script.RejectSteps
variable {mode : Bool} {old : Descriptor}


def StringReject.Outcome (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (mode : Bool) (out : E .t_out) : Prop :=
  if mode then Execution.Derives cfg (.expr st cx (F.spec_error_1 F.native_error_type_0) out)
  else out = F.out_ter_2 st F.false_0

def StringReject.falseValue : E .t_value := F.false_0

theorem StringReject.no_value : StringReject.falseValue.val = no := by
  change op {} "value_prim" [op {} "prim_bool" [op {} "false" []]] = _
  have ok : no.ok = true := by simp [no,flag,T.ok]
  rw [compute_eq (xs:=[]) (v:=no) r286 rfl rfl,compute_eq (v:=no) r437 (single_ok ok) rfl]
  exact compute_eq r1016 (single_ok ok) rfl

theorem StringReject.cst (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_error_or_cst" [flag mode,atom "native_error_type",no]) :
    StringReject.Outcome cfg st cx mode out := by
  have kind : F.native_error_type_0.val = atom "native_error_type" := node_eq (xs:=[]) r318 rfl
  cases at_spec_error_or_cst run code (quiet rfl) with
  | red_spec_error_or_cst_true _ _ err _ _ raised =>
    obtain ⟨b,e,_⟩ := triple (unwrap r720 code).2
    have same : err = F.native_error_type_0 := Subtype.ext (e.trans kind.symm)
    have eq : true = mode := (Bits.flag_eq _ _).mp
      ((compute_eq (xs:=[]) (v:=yes) r996 rfl rfl).symm.trans b)
    subst err mode
    exact raised
  | red_spec_error_or_cst_false _ _ _ val =>
    obtain ⟨b,_,x⟩ := triple (unwrap r720 code).2
    have eq : false = mode := (Bits.flag_eq _ _).mp
      ((compute_eq (xs:=[]) (v:=no) r286 rfl rfl).symm.trans b)
    have value : val = StringReject.falseValue := Subtype.ext (x.trans StringReject.no_value.symm)
    subst val mode
    rfl

theorem StringReject.result (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_reject" [flag mode]) :
    StringReject.Outcome cfg st cx mode out := by
  cases at_spec_object_define_own_prop_reject run code (quiet rfl) with
  | red_spec_object_define_own_prop_reject _ _ b _ next =>
    have same := singleton (unwrap r823 code).2
    apply StringReject.cst next
    change op {} "spec_error_or_cst"
      [b.val,F.native_error_type_0.val,StringReject.falseValue.val] = _
    have kind : F.native_error_type_0.val = atom "native_error_type" := node_eq (xs:=[]) r318 rfl
    rw [same,kind,StringReject.no_value]
    exact node_eq r720 (by simp [flag,no,atom_clean,T.ok])

theorem StringReject.raises (done : StringReject.Outcome cfg st cx mode out) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_reject_1 (StringDefine.throwing mode)) out) := by
  apply Execution.Derives.red_spec_object_define_own_prop_reject
  cases mode
  · change out = F.out_ter_2 st F.false_0 at done
    subst out
    exact .red_spec_error_or_cst_false st cx F.native_error_type_0 StringReject.falseValue
  · exact .red_spec_error_or_cst_true st cx F.native_error_type_0 StringReject.falseValue out done

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.no_value
#print axioms JsProof.JSCert.Source.StringReject.cst
#print axioms JsProof.JSCert.Source.StringReject.result
#print axioms JsProof.JSCert.Source.StringReject.raises
