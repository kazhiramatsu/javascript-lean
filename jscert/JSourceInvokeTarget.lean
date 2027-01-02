import JSourceInvokeArguments

/-! A reference-free callee at an allocated user address. The
callability check is made on the store after evaluating the operands.
The syntactic eval bit and the preallocated eval identity are distinct. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}

def receiver : E .t_value := F.value_prim_1 F.undef_0
def callee (n : Nat) := F.resvalue_value_1 (boxed n)

theorem undefinedAt (s : T) : Typed.Invariant.Value s receiver.val :=
  WithStmt.undef_value.symm ▸ Typed.Invariant.Value.primitive .undef

theorem undefined_out (state : StateOK st.val) :
    (F.out_ter_2 st receiver).val = normalOut st.val undef := by
  rw [value_out state (undefinedAt _)]
  exact congrArg (normalOut _) WithStmt.undef_value

theorem callee_eq (n : Nat) : (callee n).val = ArgObject.addr n := by
  change op {} "resvalue_value" [(boxed n).val] = _
  rw [boxed_value]
  exact compute_eq r485 (single_ok (pointer_clean _)) rfl

theorem result_eq (n : Nat) : (F.res_normal_1 (callee n)).val = result "normal" (ArgObject.addr n) := by
  change op {} "res_normal" [(callee n).val] = _
  rw [callee_eq]
  exact compute_eq r472 (single_ok (pointer_clean _)) rfl

theorem not_reference {r : E .t_ref} : (F.resvalue_ref_1 r).val ≠ ArgObject.addr n := by
  intro eq
  have shape := WithStmt.read_as r484 rfl eq
  have ok : r.val.ok = true := shape.symm ▸ pointer_clean n
  obtain ⟨_,_,_,field⟩ := Stored.typed r.property ok
  rw [field] at shape
  cases shape

theorem ordinary_syntax (cmds : List Param.Command) (ok : source.val.ok = true) :
    F.is_syntactic_eval_1 (Creation.anonymous cmds source) = F.false_0 := by
  apply Subtype.ext
  change op {} _ [(Creation.anonymous cmds source).val] = _
  rw [Creation.anonymous_eq cmds ok,false_bit]
  have clean : (Creation.syntaxTree cmds source).ok = true := by
    unfold Creation.syntaxTree
    rw [T.ok]
    exact three_ok Catch.none_ok Binding.names_ok (Binding.function_ok cmds ok)
  exact compute_eq r301 (single_ok clean) rfl

theorem eval_address : F.prealloc_global_eval_0.val = loc 26 :=
  (WithStmt.preset r402).trans rfl

theorem not_eval (n : Nat) : (pointer n) ≠ F.prealloc_global_eval_0 := by
  intro eq
  have wrong : n + 65536 = 26 := loc_inj.mp ((congrArg Subtype.val eq).trans eval_address)
  omega

theorem object_type {x : E .t_value} (addr : x.val = ArgObject.addr n) :
    F.type_of_1 x = F.type_object_0 := by
  apply Subtype.ext
  change op {} "type_of" [x.val] = op {} "type_object" []
  rw [addr]
  exact (compute_eq (v := atom "type_object") r1001 (single_ok (pointer_clean _)) rfl).trans
    (node_eq (xs := []) r1000 rfl).symm

structure Dispatch (st : St) (n : Nat) (args : E (.seq .t_value)) : Prop where
  state : StateOK st.val
  live : IsObj (getObj st.val (ArgObject.addr n))
  method : slot (getObj st.val (ArgObject.addr n)) "object_call_" = present (atom "call_default")
  clean : args.val.ok = true

theorem Dispatch.callable (h : Dispatch st n args) : holds (F.is_callable_2 st (pointer n)) := by
  change op {} "is_callable" [st.val,(boxed n).val] = yes
  rw [boxed_value]
  rw [compute_eq (v := flag ((callSlot st.val (ArgObject.addr n)).tag == "Some"))
    r300 (both_ok h.state.clean (pointer_clean _)) rfl]
  change flag ((slot (getObj st.val (ArgObject.addr n)) "object_call_").tag == "Some") = yes
  rw [h.method]
  rfl

theorem Dispatch.exclude (h : Dispatch st n args) {x : E .t_value} (addr : x.val = ArgObject.addr n) :
    ¬ (F.type_of_1 x ≠ F.type_object_0 ∨
       ∃ l : E .t_object_loc, x = F.value_object_1 l ∧ ¬holds (F.is_callable_2 st l)) := by
  rintro (bad | ⟨l,eq,bad⟩)
  · exact bad (object_type addr)
  · have same : l = pointer n :=
      Subtype.ext (WithStmt.read_as r1015 rfl ((congrArg Subtype.val eq).symm.trans addr))
    exact bad (same.symm ▸ h.callable)

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.undefinedAt
#print axioms JsProof.JSCert.Source.Invoke.undefined_out
#print axioms JsProof.JSCert.Source.Invoke.callee_eq
#print axioms JsProof.JSCert.Source.Invoke.result_eq
#print axioms JsProof.JSCert.Source.Invoke.not_reference
#print axioms JsProof.JSCert.Source.Invoke.ordinary_syntax
#print axioms JsProof.JSCert.Source.Invoke.eval_address
#print axioms JsProof.JSCert.Source.Invoke.not_eval
#print axioms JsProof.JSCert.Source.Invoke.object_type
#print axioms JsProof.JSCert.Source.Invoke.Dispatch.callable
#print axioms JsProof.JSCert.Source.Invoke.Dispatch.exclude
