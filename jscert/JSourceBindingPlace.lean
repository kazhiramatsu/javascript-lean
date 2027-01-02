import JSourceBindingResident

/-! A concrete witness for the pointer used by the binding rule.
Allocation stops at O3, before ordinary length and prototype definitions.
Their effect on the slot table is covered separately by Slots.modified. -/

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

structure Placed (st : St) (scope : E (.seq .t_env_loc)) (cmds : List Param.Command)
    (source : E .t_string) (n : Nat) (post : St) : Prop where
  state : StateOK st.val
  chain : Chain st.val scope.val
  spelling : ∃ u, source.val = units u
  counter : Allocation st.val n
  result : post.val = insertObject st.val n (closure scope cmds source).val

variable {post : St}

theorem place (state : StateOK st.val) (counter : Allocation st.val n)
    (chain : Chain st.val scope.val) (spelling : source.val = units word)
    (cmds : List Param.Command) :
    ∃ post, Placed st scope cmds source n post :=
  let eq := allocate_pair state counter chain spelling cmds
  let alloc := (F.object_alloc_2 st (closure scope cmds source)).property
  ⟨⟨_,.second (show Has (.pair .t_object_loc .t_state)
      (pair (ArgObject.addr n) (insertObject st.val n (closure scope cmds source).val))
        from eq ▸ alloc)⟩,state,chain,⟨_,spelling⟩,counter,rfl⟩

theorem Placed.state_ok (h : Placed st scope cmds source n post) : StateOK post.val := by
  obtain ⟨_,spelling⟩ := h.spelling
  rw [h.result]
  exact h.state.insert_object h.counter (fresh_function h.state h.chain spelling cmds)

theorem Placed.growth (h : Placed st scope cmds source n post) : Later st.val post.val := by
  rw [h.result]
  exact (object_frame h.counter _).later h.state

theorem Placed.next (h : Placed st scope cmds source n post) :
    Allocation post.val (n+1) := by
  rw [h.result]
  exact h.counter.object_step _

theorem Placed.slots (h : Placed st scope cmds source n post) :
    Slots (getObj post.val (WithStmt.pointer n).val) scope.val (functionBody cmds source).val := by
  obtain ⟨_,spelling⟩ := h.spelling
  have valid : source.val.ok = true := spelling.symm ▸ text_clean _
  change Slots (getObj post.val (Heap.address n)) _ _
  rw [h.result,(h.counter.object_alloc _).2.2.1]
  exact function_slots cmds valid (h.chain.clean h.state)

theorem Placed.allocated (h : Placed st scope cmds source n post) :
    F.sym42 fn mid = F.object_alloc_2 st (closure scope cmds source) ↔
      fn = WithStmt.pointer n ∧ mid = post := by
  obtain ⟨_,spelling⟩ := h.spelling
  have response := allocate_pair h.state h.counter h.chain spelling cmds
  rw [← h.result] at response
  constructor
  · intro eq
    have raw := (congrArg Subtype.val eq).trans response
    obtain ⟨addr,next⟩ := pair_args (unwrap r42 raw).2
    exact ⟨Subtype.ext addr,Subtype.ext next⟩
  · rintro ⟨rfl,rfl⟩
    apply Subtype.ext
    exact (node_eq r42 (both_ok (WithStmt.pointer_clean n) h.state_ok.clean)).trans response.symm

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.place
#print axioms JsProof.JSCert.Source.Binding.Placed.state_ok
#print axioms JsProof.JSCert.Source.Binding.Placed.growth
#print axioms JsProof.JSCert.Source.Binding.Placed.next
#print axioms JsProof.JSCert.Source.Binding.Placed.slots
#print axioms JsProof.JSCert.Source.Binding.Placed.allocated
