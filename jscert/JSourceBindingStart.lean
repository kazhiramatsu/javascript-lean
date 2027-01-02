import JSourceBindingPlace

/-! Form a concrete live function in the initial object heap.  The UTF-16
string is retained as source metadata only.  The executable syntax is
computed from the accepted commands. -/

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

theorem source_text (src : String) : Has .t_string (text src) := by
  apply Has.utf16
  intro u mem
  obtain ⟨c,_,hit⟩ := List.mem_flatMap.mp mem
  have h : c.toNat < 1114112 := by
    have v := c.valid
    change c.toNat < 55296 ∨ 57343 < c.toNat ∧ c.toNat < 1114112 at v
    omega
  dsimp only at hit
  split at hit <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hit <;> omega

def origin (src : String) : E .t_string := ⟨_,source_text src⟩

theorem origin_ok (src : String) : (origin src).val.ok = true := text_clean _

def caller := F.execution_ctx_initial_1 (Branch.bit true)

theorem caller_ctx : Typed.Invariant.Context F.state_initial_0.val caller.val :=
  initial_typed_context (v := true) rfl

theorem caller_eq : caller.val = Concrete.ctx rootLex rootLex (loc 21) yes :=
  Typed.Invariant.projection (v := true) rfl

theorem caller_chain : Chain F.state_initial_0.val rootLex := by
  have chain := variables_chain caller_ctx
  rw [caller_eq] at chain
  exact chain

def root : E (.seq .t_env_loc) :=
  ⟨rootLex,(chain_typed initial_typed_state caller_chain.live).1⟩

theorem caller_strict : caller.val.atN 3 = flag true := by rw [caller_eq]; rfl

theorem caller_thrower : LiveAccessor F.state_initial_0.val (some 73) := by
  rw [state_projection]
  exact thrower_live

theorem opened (placed : Placed F.state_initial_0 root cmds (origin src) n st) :
    FreshEval st caller (n+1) :=
  ⟨placed.state_ok,caller_ctx.later placed.growth,placed.next⟩

theorem opened_frame (placed : Placed F.state_initial_0 root cmds (origin src) n st) :
    Frame (opened placed).store (inEval caller (n+1)) (index (n+1)) := by
  have start := opened placed
  refine ⟨start.record,start.layout.context,start.inherits.2.trans caller_strict,
    ⟨_,start.lexical⟩,?_,start.layout.growth.accessor _ (placed.growth.accessor _ caller_thrower)⟩
  rw [start.ctx_eq,(eval_fields start.context (n+1)).2.1]
  exact ⟨_,rfl⟩

theorem opened_slots (placed : Placed F.state_initial_0 root cmds (origin src) n st) :
    Slots (getObj (opened placed).store.val (WithStmt.pointer n).val)
      root.val (functionBody cmds (origin src)).val :=
  placed.slots.transfer (placed.next.env_alloc nilV (envDecl nilV)).2.2.2.2

theorem opened_counter (placed : Placed F.state_initial_0 root cmds (origin src) n st) :
    Allocation (opened placed).store.val (n+2) :=
  placed.next.env_step _

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.source_text
#print axioms JsProof.JSCert.Source.Binding.origin_ok
#print axioms JsProof.JSCert.Source.Binding.caller_ctx
#print axioms JsProof.JSCert.Source.Binding.caller_eq
#print axioms JsProof.JSCert.Source.Binding.caller_chain
#print axioms JsProof.JSCert.Source.Binding.caller_strict
#print axioms JsProof.JSCert.Source.Binding.caller_thrower
#print axioms JsProof.JSCert.Source.Binding.opened
#print axioms JsProof.JSCert.Source.Binding.opened_frame
#print axioms JsProof.JSCert.Source.Binding.opened_slots
#print axioms JsProof.JSCert.Source.Binding.opened_counter
