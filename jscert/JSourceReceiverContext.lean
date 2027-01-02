import JSourceGetterAgreement
import JPreservationEquivalence
import JSiteDataAccessQuery

/-! Give any allocated object a context with the root lexical chain
    and a chosen strictness bit. Prove both AST forms resolve to the
    same reference before dereferencing invokes the accessor. -/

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


def Receiver.context (i : Nat) (strict : Bool) :=
  let b := StringDefine.throwing strict
  let lex := F.execution_ctx_lexical_env_1 (F.execution_ctx_initial_1 b)
  F.execution_ctx_intro_same_3 lex (F.value_object_1 (Binder.address i)) b

theorem Receiver.binding (i : Nat) (strict : Bool) :
    (Receiver.context i strict).val = ctx rootLex rootLex (loc i) (flag strict) := by
  let b := StringDefine.throwing strict
  have clean := (initial_typed_context (StringDefine.mode_eq strict)).clean initial_typed_state
  have lex : (F.execution_ctx_lexical_env_1 (F.execution_ctx_initial_1 b)).val = rootLex := by
    change op {} "execution_ctx_lexical_env" [(F.execution_ctx_initial_1 b).val] = _
    rw [compute_eq (v := (F.execution_ctx_initial_1 b).val.atN 0) r188 (single_ok clean) rfl,
      Typed.Invariant.projection (b := b) (StringDefine.mode_eq strict)]
    rfl
  have self : (F.value_object_1 (Binder.address i)).val = loc i := Binder.location_image rfl
  change op {} "execution_ctx_intro_same"
    [(F.execution_ctx_lexical_env_1 (F.execution_ctx_initial_1 b)).val,
    (F.value_object_1 (Binder.address i)).val,(StringDefine.throwing strict).val] = _
  rw [lex,self,StringDefine.mode_eq]
  exact compute_eq r187 (three_ok (initial_chain.clean initial_state)
    (by simp [loc,T.ok]) (Branch.boolean_clean _)) rfl

theorem Receiver.root (state : StateOK st.val) : Chain st.val rootLex := by
  obtain ⟨n,a⟩ := state.allocation
  refine ⟨initial_chain.list,initial_chain.unique,initial_chain.last,?_⟩
  intro k h
  have same : k = globalEnv := List.mem_singleton.mp h
  exact same.symm ▸ a.global

theorem Receiver.live (state : StateOK st.val) (self : IsObj (getObj st.val (loc i)))
    (strict : Bool) : Typed.Invariant.Context st.val (Receiver.context i strict).val := by
  rw [Receiver.binding]
  exact .mk strict (Receiver.root state) (Receiver.root state) ⟨[],rfl⟩ (.object self)

theorem Receiver.slots (state : StateOK st.val) (self : IsObj (getObj st.val (loc i)))
    (strict : Bool) :
    let env := Receiver.context i strict
    (F.execution_ctx_this_binding_1 env).val = loc i ∧
      (F.execution_ctx_strict_1 env).val = flag strict := by
  intro env
  have clean := (Receiver.live state self strict).clean state
  constructor
  · change op {} "execution_ctx_this_binding" [(Receiver.context i strict).val] = _
    rw [compute_eq (v := (Receiver.context i strict).val.atN 2) r190
      (single_ok clean) rfl,Receiver.binding]
    rfl
  · change op {} "execution_ctx_strict" [(Receiver.context i strict).val] = _
    rw [compute_eq (v := (Receiver.context i strict).val.atN 3) r189
      (single_ok clean) rfl,Receiver.binding]
    rfl

def Receiver.access (key : E .t_string) (dot : Bool) :=
  if dot then F.expr_member_2 F.expr_this_0 key else
    F.expr_access_2 F.expr_this_0 (F.expr_literal_1 (F.literal_string_1 key))

theorem Receiver.target (state : StateOK st.val) (self : IsObj (getObj st.val (loc i)))
    (name : key.val = units word) (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) :
    Local.Target cfg st (Receiver.context i strict) (Receiver.access key dot).val
      st (PropertyRef.raw i word strict) := by
  have env := Receiver.live state self strict
  obtain ⟨address,flag⟩ := Receiver.slots state self strict
  cases dot with
  | false => exact PropertyRef.this_target (execution_projects cfg) state env address flag name valid
  | true => exact PropertyRef.this_member (execution_projects cfg) state env address flag name valid

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.binding
#print axioms JsProof.JSCert.Source.Receiver.root
#print axioms JsProof.JSCert.Source.Receiver.live
#print axioms JsProof.JSCert.Source.Receiver.slots
#print axioms JsProof.JSCert.Source.Receiver.target
