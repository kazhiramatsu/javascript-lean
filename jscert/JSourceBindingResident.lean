import JSourceBindingLinked

/-! The object built by the first stages of the function constructor
is admissible for the real heap allocator. No post-state is assumed. -/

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
  {s t x m : T} {n i j : Nat} {word : Values.Text}

theorem Internal.methods (s : T) : Internal s callable.val := by
  rw [callable_eq,getter_eq]
  apply Internal.batch
  · apply (Internal.empty s).install
    simp [atom,Linked,LinkedAll]
  · simp [calls,present,atom,Linked,LinkedAll]

theorem resident (state : StateOK s) (chain : Chain s scope.val)
    (spelling : source.val = units word) (cmds : List Param.Command) :
    Internal s (seed scope ArgObject.formal (functionBody cmds source)).val := by
  have valid : source.val.ok = true := spelling.symm ▸ text_clean _
  rw [seed_eq (chain.clean state) (ArgObject.formal_eq.symm ▸ names_ok)
    (function_ok cmds valid),ArgObject.formal_eq]
  apply (Internal.methods s).batch
  have code := linked_function s cmds spelling
  have scopeOK := linked_scope state chain
  simp [details,absent,atom,present,ls,GuardInput.key,units,Linked,LinkedAll,LiveValue,
    scopeOK,code]

theorem Internal.closed (h : Internal s x) (state : StateOK s)
    (slots : Slots x capture function) (chain : Chain s capture) : Fresh s x := by
  obtain ⟨m,rfl,list,unique,mapped,entries⟩ := h.content
  have proto : IsObj (getObj s (loc 16)) := state.builtin (by decide +kernel)
  have object : LiveObject s shape :=
    ⟨List.nodup_nil,fun i eq => (Option.some.inj eq) ▸ proto,by intro _ _ none; cases none⟩
  have methods : Linked s m := by
    rw [list,ls,Linked]
    exact LinkedAll.of_mem entries
  refine ⟨slots.object,?_,unique,mapped,⟨_,rfl⟩,?_,.inr ⟨capture,slots.scope,chain⟩⟩
  · simp [record,Linked,LinkedAll,object,text,units,LiveValue,methods]
  · exact .inr ⟨16,rfl,(state.objects _ ((state.domain _).mp proto)).chain⟩

def closure (scope : E (.seq .t_env_loc)) (cmds : List Param.Command) (source : E .t_string) :=
  seed scope ArgObject.formal (functionBody cmds source)

theorem fresh_function (state : StateOK s) (chain : Chain s scope.val)
    (spelling : source.val = units word) (cmds : List Param.Command) :
    Fresh s (closure scope cmds source).val := by
  have valid : source.val.ok = true := spelling.symm ▸ text_clean _
  exact (resident state chain spelling cmds).closed state
    (function_slots cmds valid (chain.clean state)) chain

theorem allocate_pair (state : StateOK st.val) (alloc : Allocation st.val n)
    (chain : Chain st.val scope.val) (spelling : source.val = units word)
    (cmds : List Param.Command) :
    (F.object_alloc_2 st (closure scope cmds source)).val =
      pair (ArgObject.addr n) (insertObject st.val n (closure scope cmds source).val) := by
  have closed := fresh_function state chain spelling cmds
  exact compute_eq r323 (both_ok state.clean closed.live.clean)
    (by obtain ⟨m,e,eq⟩ := alloc.layout; change compute _ _ [st.val,_] = _; rw [eq]; rfl)

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.Internal.methods
#print axioms JsProof.JSCert.Source.Binding.resident
#print axioms JsProof.JSCert.Source.Binding.Internal.closed
#print axioms JsProof.JSCert.Source.Binding.fresh_function
#print axioms JsProof.JSCert.Source.Binding.allocate_pair
