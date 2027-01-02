import JSourceSetterAllowed

/-! A two-way reduction of the raw write judgment. The strict flag
    only governs the failure to find a setter. A present setter handles
    the write regardless of strictness and receiver extensibility. -/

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

open Typed.Invariant.Script.AddSteps
variable {g setter parent : Option Nat} {en co : Bool}
  {expr : E .t_ext_expr} {b : E .t_bool} {n : Nat} {d : Option Descriptor}
  {k : E .t_string} {p : Getter}

theorem Setter.dispatch
    (path : Inherited.Path st word l (some (.accessor g (some i) en co)))
    (ok : StateOK st.val) (slots : Property.Methods st l)
    (valid : Text.Valid word) (name : key.val = units word)
    (value : x.val.ok = true) (flag_ok : b.val.ok = true) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key x b) out) ↔
      Setter.Invoke cfg st cx i l x out := by
  have spelling : key.val.ok = true := by rw [name];exact text_clean _
  rw [PutAttempt.dispatch ok path.valid.2 spelling slots value flag_ok]
  constructor
  · rintro ⟨_,prior,can,next⟩
    have bit : prior = F.out_ter_2 st F.true_0 :=
      (Setter.can_put path ok slots valid name).mp can
    apply Setter.two path ok valid name value flag_ok next
    change op {} "spec_object_put_2" [(F.value_object_1 l).val,l.val,key.val,x.val,
      b.val,prior.val] = _
    rw [Property.receiver path.valid.2,bit,FreshDefine.success ok.clean]
    exact node_eq r846 (Property.six_ok path.valid.2 path.valid.2 spelling value flag_ok
      (Property.on_clean ok))
  · intro run
    exact ⟨has_method ok path.valid.2 (node_eq (xs:=[]) r359 rfl)
      (node_eq (xs:=[]) r138 rfl) slots.put,F.out_ter_2 st F.true_0,
      (Setter.can_put path ok slots valid name).mpr rfl,Setter.replay path valid name run⟩

theorem Setter.blocked
    (path : Inherited.Path st word l (some (.accessor g none en co)))
    (ok : StateOK st.val) (alloc : Allocation st.val n) (slots : Property.Methods st l)
    (valid : Text.Valid word) (name : key.val = units word)
    (value : x.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 l key x (StringDefine.throwing strict)) out) ↔
      out = PutAttempt.last ok alloc strict := by
  have spelling : key.val.ok = true := by rw [name];exact text_clean _
  rw [PutAttempt.dispatch ok path.valid.2 spelling slots value (StringDefine.clean strict)]
  constructor
  · rintro ⟨_,prior,test,next⟩
    have can : prior = F.out_ter_2 st F.false_0 :=
      (Setter.can_put path ok slots valid name).mp test
    have bit : prior.val = normalOut st.val no := by
      rw [can]
      exact bit_out ok false_bit
    apply PutAttempt.false_test (c:=l.val) (m:=l.val) (t:=key.val) (a:=x.val) ok alloc next
    change op {} "spec_object_put_2" [(F.value_object_1 l).val,l.val,key.val,x.val,
      (StringDefine.throwing strict).val,prior.val] = _
    rw [Property.receiver path.valid.2,bit,StringDefine.mode_eq]
    exact node_eq r846 (Property.six_ok path.valid.2 path.valid.2 spelling value
      (by simp [flag,T.ok]) (Outcome.clean (.terminated ok (.normal (.value (.primitive (.boolean false)))))))
  · rintro rfl
    exact ⟨has_method ok path.valid.2 (node_eq (xs:=[]) r359 rfl)
      (node_eq (xs:=[]) r138 rfl) slots.put,F.out_ter_2 st F.false_0,
      (Setter.can_put path ok slots valid name).mpr rfl,
      .red_spec_object_put_2_false st st cx _ l key x _ _ (PutAttempt.raise ok alloc cfg cx strict)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.dispatch
#print axioms JsProof.JSCert.Source.Setter.blocked
