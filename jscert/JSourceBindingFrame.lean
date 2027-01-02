import JSourceBindingLaunch

/-! Recover a typed variable-environment split from the actual context.
Only the two heads need to agree.  The caller may supply any earlier heap
and enclosing scopes for which the frame and values are live. -/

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
  {e : Expression} {out : E .t_out} {l : T} {fn : E .t_object_loc} {code : E .t_prog}
  {args : E (.seq .t_value)} {ns : E (.seq .t_string)} {env : E .t_env_loc}
  {tail : E (.seq .t_env_loc)} {vs : List Flow.Val} {cmds : List Param.Command}
  {src : String} {ptr p : T}

theorem chain_typed {s : T} {xs : List T} (state : StateOK s)
    (bound : ∀ x ∈ xs, Bound (s.atN 1) x) :
    Has (.seq .t_env_loc) (ls xs) ∧ (ls xs).ok = true := by
  induction xs with
  | nil => exact ⟨has_op (.group4 .nil_0) .nil (compute_eq r321 rfl rfl),Catch.nil_ok⟩
  | cons x rest ih =>
    have atX := bound x (.head _)
    obtain ⟨ty,ok⟩ := ih (fun y member => bound y (.tail _ member))
    have xOK := state.env_clean atX
    obtain ⟨i,eq⟩ := state.env_index atX
    let a : E .t_env_loc := ⟨x,eq.symm ▸ Has.envId i⟩
    let tail : E (.seq .t_env_loc) := ⟨_,ty⟩
    have list : (F.sym47 a tail).val = ls (x :: rest) := compute_eq r47 (both_ok xOK ok) rfl
    refine ⟨list ▸ (F.sym47 a tail).property,?_⟩
    simp only [ls,T.ok,List.all_cons,xOK,Bool.true_and]
    simpa only [ls,T.ok] using ok

theorem variables_chain {s c : T} (context : Typed.Invariant.Context s c) :
    Chain s (c.atN 1) := by
  cases context with
  | mk _ _ h => exact h

structure Frame (st : St) (cx : Ctx) (l : T) : Prop where
  record : Record st.val l nilV
  context : Typed.Invariant.Context st.val cx.val
  strict : cx.val.atN 3 = flag true
  lexical : ∃ rest, (cx.val.atN 0).args = l :: rest
  variables : ∃ rest, (cx.val.atN 1).args = l :: rest
  thrower : LiveAccessor st.val (some 73)

theorem Frame.head (h : Frame st cx l) :
    ∃ env tail, F.execution_ctx_variable_env_1 cx = F.sym47 env tail ∧
      env.val = l ∧ tail.val.ok = true := by
  have state := h.record.state
  have chain := variables_chain h.context
  obtain ⟨rest,list⟩ := h.variables
  obtain ⟨typed,ok⟩ := chain_typed (xs := rest) state
    (fun y member => chain.live y (by rw [list]; exact .tail _ member))
  refine ⟨h.record.whereAt,⟨_,typed⟩,Subtype.ext ?_,rfl,ok⟩
  change op {} _ [cx.val] = op {} "::" [l,ls rest]
  rw [compute_eq (v := cx.val.atN 1) r191 (single_ok (h.context.clean state)) rfl]
  exact (chain.list.trans (congrArg ls list)).trans
    (compute_eq r47 (both_ok (state.env_clean h.record.live) ok) rfl).symm

def Frame.formals (h : Frame st cx l) (input : Formal.Values st.val vs) :=
  h.record.installed GuardInput.name false input.input

theorem Frame.cell (h : Frame st cx l) (input : Formal.Values st.val vs) :
    Cell (h.formals input).val l (Immutable.singleton (GuardInput.actual vs))
      GuardInput.key false (.val (GuardInput.actual vs)) :=
  h.record.install GuardInput.name false input.input

theorem Frame.growth (h : Frame st cx l) (input : Formal.Values st.val vs) :
    Later st.val (h.formals input).val :=
  (h.record.edited GuardInput.key (mode false) (.val (GuardInput.actual vs))).later

theorem Frame.probe (h : Frame st cx l) (input : Formal.Values st.val vs) :
    Asked cfg (h.formals input) cx l (units arguments) false :=
  (h.cell input).toRecord.skipped arguments_name (Immutable.absent _)

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.chain_typed
#print axioms JsProof.JSCert.Source.Binding.variables_chain
#print axioms JsProof.JSCert.Source.Binding.Frame.head
#print axioms JsProof.JSCert.Source.Binding.Frame.cell
#print axioms JsProof.JSCert.Source.Binding.Frame.growth
#print axioms JsProof.JSCert.Source.Binding.Frame.probe
