import JSourceBindingSeed

/-! Internal slots read by Call and FunctionDeclarationInstantiation.
A property definition may replace the entire ordinary object payload
without disturbing these four slots. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Binding
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal nil_eq six seven eight arguments spelling
  bit_out false_bit atom_clean text_clean functions_empty variables_empty)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid ready : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

variable {scope : E (.seq .t_env_loc)} {bd : E .t_funcbody} {source : E .t_string}
  {o : Objects.Object} {owner capture formal function : T}

structure Slots (owner capture function : T) : Prop where
  object : IsObj owner
  keyed : Keyed owner
  call : slot owner "object_call_" = present (atom "call_default")
  scope : slot owner "object_scope_" = present capture
  formal : slot owner "object_formal_parameters_" = present names
  body : slot owner "object_code_" = present function

theorem seed_slots (ctx : scope.val.ok = true) (body : bd.val.ok = true) :
    Slots (seed scope ArgObject.formal bd).val scope.val bd.val := by
  rw [seed_eq ctx (ArgObject.formal_eq.symm ▸ names_ok) body,ArgObject.formal_eq]
  refine ⟨callable_ok.1.slots _ ?_,keyed_batch callable_ok.2 _,?_,?_,?_,?_⟩
  · simp [details,present_ok ctx,present_ok body,
      show (present (ls [GuardInput.key])).ok = true from present_ok names_ok,Catch.none_ok]
  · rw [call_key.updates callable_ok.2,call_value]
    rfl
  · rw [scope_key.updates callable_ok.2]
    rfl
  · rw [formals_key.updates callable_ok.2]
    rfl
  · rw [code_key.updates callable_ok.2]
    rfl

theorem Slots.modified (h : Slots owner capture function) (change : Objects.Object → Objects.Object) :
    Slots (Concrete.modify owner change) capture function := by
  refine ⟨h.object.modified _,?_,(call_key.preserve h.keyed change).trans h.call,
    (scope_key.preserve h.keyed change).trans h.scope,
    (formals_key.preserve h.keyed change).trans h.formal,
    (code_key.preserve h.keyed change).trans h.body⟩
  obtain ⟨a,c,m,rfl,u⟩ := h.keyed
  exact ⟨change a,c,m,rfl,u⟩

theorem Slots.transfer {s t ptr : T}
    (h : Slots (getObj s ptr) capture function) (heap : t.atN 0 = s.atN 0) :
    Slots (getObj t ptr) capture function := by
  rw [getObj,heap]
  exact h

theorem read_method {ty : Ty} {marker : E (.slot (.opt ty))} {label : String}
    {result : E ty} {value : T} (tag : marker.val = atom label)
    (state : StateOK st.val) (valid : fn.val.ok = true)
    (lookup : slot (getObj st.val fn.val) label = present value) (ok : value.ok = true) :
    holds (F.object_method_4 marker st fn (F.Some_1 result)) ↔ result.val = value := by
  change op {} "object_method" [marker.val,st.val,fn.val,op {} "Some" [result.val]] = yes ↔ _
  rw [tag, Script.Global.method]
  change _ ∧ _ = slot (getObj st.val fn.val) label ↔ _
  rw [lookup]
  refine ⟨fun h => present_view h.2,fun eq => ?_⟩
  rw [eq,show op {} "Some" [value] = present value from node_eq r70 (single_ok ok)]
  exact ⟨Catch.four_ok (atom_clean _) state.clean valid (present_ok ok),rfl⟩

theorem Slots.read_scope (h : Slots (getObj st.val fn.val) capture function)
    (state : StateOK st.val) (valid : fn.val.ok = true) (ok : capture.ok = true) :
    holds (F.object_method_4 F.object_scope__0 st fn (F.Some_1 scope)) ↔ scope.val = capture :=
  read_method (node_eq (xs := []) r361 rfl) state valid h.scope ok

theorem Slots.read_body (h : Slots (getObj st.val fn.val) capture function)
    (state : StateOK st.val) (valid : fn.val.ok = true) (ok : function.ok = true) :
    holds (F.object_method_4 F.object_code__0 st fn (F.Some_1 bd)) ↔ bd.val = function :=
  read_method (node_eq (xs := []) r332 rfl) state valid h.body ok

theorem Slots.read_call {method : E .t_call} (h : Slots (getObj st.val fn.val) capture function)
    (state : StateOK st.val) (valid : fn.val.ok = true) :
    holds (F.object_method_4 F.object_call__0 st fn (F.Some_1 method)) ↔
      method = F.call_default_0 := by
  rw [read_method (label := "object_call_") (node_eq (xs := []) r327 rfl)
    state valid h.call (atom_clean _)]
  have callEq : F.call_default_0.val = atom "call_default" := node_eq (xs := []) r140 rfl
  exact ⟨fun eq => Subtype.ext (eq.trans callEq.symm),fun eq => eq.symm ▸ callEq⟩

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.seed_slots
#print axioms JsProof.JSCert.Source.Binding.Slots.modified
#print axioms JsProof.JSCert.Source.Binding.Slots.transfer
#print axioms JsProof.JSCert.Source.Binding.read_method
#print axioms JsProof.JSCert.Source.Binding.Slots.read_scope
#print axioms JsProof.JSCert.Source.Binding.Slots.read_body
#print axioms JsProof.JSCert.Source.Binding.Slots.read_call
