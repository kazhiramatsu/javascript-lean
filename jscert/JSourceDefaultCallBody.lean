import JSourceDefaultCallIntercept

/-!
Resolve the optional code slot. For a nonempty body the execution includes
the actual program and its return handler. Missing and empty code perform
a single normal completion in the initial state.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.DefaultCall
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal atom_clean)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st ready after : E .t_state} {cx : E .t_execution_ctx}
  {e : Expression} {out : E .t_out} {seen : E .t_out} {fn : E .t_object_loc} {scope : E (.seq .t_env_loc)}
  {args : E (.seq .t_value)} {recv : E .t_value} {vs : List Flow.Val}
  {cmds : List Param.Command} {source : E .t_string} {src : String} {v : Flow.Val}
  {x r w s : T}

variable {bd : E .t_funcbody} {choice : E (.opt .t_funcbody)}

def empty (choice : E (.opt .t_funcbody)) : Prop :=
  choice = F.None_0 ∨ ∃ body, choice = F.Some_1 body ∧ holds (F.funcbody_empty_1 body)

theorem excludes (nonempty : ¬ holds (F.funcbody_empty_1 bd))
    (none : empty choice) (same : choice.val = present bd.val) : False := by
  rcases none with rfl | ⟨body,rfl,blank⟩
  · exact none_ne_some same
  · have : body = bd := Subtype.ext (Binding.present_view same)
    exact nonempty (this ▸ blank)

theorem branches (run : Execution.Derives cfg (.expr st cx e out))
    (shape : e.val = .node "spec_call_default_2" [choice.val]) :
    (∃ body seen, choice = F.Some_1 body ∧ ¬ holds (F.funcbody_empty_1 body) ∧
      Execution.Derives cfg (.prog st cx (F.funcbody_prog_1 body) seen) ∧
      Execution.Derives cfg (.expr st cx (F.spec_call_default_3_1 seen) out)) ∨
    (empty choice ∧ Execution.Derives cfg
      (.expr st cx (F.spec_call_default_3_1 (F.out_ter_2 st (F.res_normal_1 F.undef_0))) out)) := by
  cases at_spec_call_default_2 run shape (quiet rfl) with
  | red_spec_call_default_2_body _ _ body seen _ nonempty program finish =>
    exact .inl ⟨body,seen,Subtype.ext (singleton (unwrap r590 shape).2).symm,nonempty,program,finish⟩
  | red_spec_call_default_2_empty_body _ _ slot _ blank finish =>
    have eq : slot = choice := Subtype.ext (singleton (unwrap r590 shape).2)
    exact .inr ⟨eq ▸ (show empty slot from blank),finish⟩

theorem body (ok : bd.val.ok = true) (nonempty : ¬ holds (F.funcbody_empty_1 bd)) :
    Execution.Derives cfg (.expr st cx (F.spec_call_default_2_1 (F.Some_1 bd)) out) ↔
      ∃ seen, Execution.Derives cfg (.prog st cx (F.funcbody_prog_1 bd) seen) ∧
        Execution.Derives cfg (.expr st cx (F.spec_call_default_3_1 seen) out) := by
  have shape : (F.spec_call_default_2_1 (F.Some_1 bd)).val =
      .node "spec_call_default_2" [present bd.val] := by
    change op {} _ [op {} "Some" [bd.val]] = _
    rw [show op {} "Some" [bd.val] = present bd.val from node_eq r70 (single_ok ok)]
    exact node_eq r590 (single_ok (Binding.present_ok ok))
  constructor
  · intro run
    have same : (F.Some_1 bd).val = present bd.val := node_eq r70 (single_ok ok)
    rcases branches (choice := F.Some_1 bd) run (shape.trans (by rw [same])) with
      ⟨b,seen,eq,_,program,finish⟩ | ⟨no,_⟩
    · have he : b = bd := Subtype.ext (Binding.present_view ((congrArg Subtype.val eq).symm.trans same))
      subst b
      exact ⟨seen,program,finish⟩
    · exact False.elim (excludes nonempty no same)
  · rintro ⟨seen,program,finish⟩
    exact .red_spec_call_default_2_body _ _ _ _ _ nonempty program finish

theorem blank (state : StateOK st.val) (ok : choice.val.ok = true) (no : empty choice) :
    Execution.Derives cfg (.expr st cx (F.spec_call_default_2_1 choice) out) ↔
      out.val = normalOut st.val Concrete.undef := by
  have last := (Exit.normal (.value (.primitive .undef))).iff
    (cfg := cfg) (st := st) (cx := cx) (out := out) state (undefined_out state)
  have shape : (F.spec_call_default_2_1 choice).val = .node "spec_call_default_2" [choice.val] :=
    node_eq r590 (single_ok ok)
  constructor
  · intro run
    rcases branches run shape with ⟨bd,_,rfl,nonempty,_,_⟩ | ⟨_,finish⟩
    · have clean : bd.val.ok = true := single_arg ok
      exact False.elim (excludes nonempty no (node_eq r70 (single_ok clean)))
    · exact last.mp finish
  · exact fun eq => .red_spec_call_default_2_empty_body _ _ _ _ no (last.mpr eq)

theorem program (h : Binding.Complete cfg ready cx cmds vs after) (ok : source.val.ok = true) :
    Execution.Derives cfg (.expr ready cx
      (F.spec_call_default_2_1 (F.Some_1 (Binding.functionBody cmds source))) out) ↔
      out.val = normalOut after.val (.val (Param.result cmds vs)) := by
  have valid : Invariant.Value after.val (.val (Param.result cmds vs)) := (h.stored.read cfg).result
  have exit := Exit.returned valid
  rw [body (Binding.function_ok cmds ok) (Binding.not_empty cmds ok),Binding.program_eq cmds ok]
  constructor
  · rintro ⟨seen,run,finish⟩
    exact (exit.iff h.sequence.effect.final (h.exec.mp run)).mp finish
  · intro eq
    obtain ⟨seen,run⟩ := h.program
    exact ⟨seen,run,(exit.iff h.sequence.effect.final (h.exec.mp run)).mpr eq⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.excludes
#print axioms JsProof.JSCert.Source.DefaultCall.branches
#print axioms JsProof.JSCert.Source.DefaultCall.body
#print axioms JsProof.JSCert.Source.DefaultCall.blank
#print axioms JsProof.JSCert.Source.DefaultCall.program
