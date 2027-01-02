import JSourceBindingStart

/-!
Non-vacuous strict binding instances. Use the empty environment push shared
by direct eval and function entry to exhibit a frame. These theorems cover
allocation of O3, binding and program evaluation. They do not use a call-site
or continuation assumption.
-/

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

variable {post after : St}

def Initial (cfg : Input) (src : String) (cmds : List Param.Command) (vs : List Flow.Val) :=
  ∃ (n : Nat) (created : St)
    (placed : Placed F.state_initial_0 root cmds (origin src) n created),
    F.sym42 (WithStmt.pointer n) created =
      F.object_alloc_2 F.state_initial_0 (closure root cmds (origin src)) ∧
    ∃ mid post ready after,
      Session cfg (opened placed).store (inEval caller (n+1)) (WithStmt.pointer n)
        (index (n+1)) vs src cmds (n+2) mid post ready after ∧
      Slots (getObj ready.val (WithStmt.pointer n).val) root.val (functionBody cmds (origin src)).val ∧
      Allocation ready.val (n+4)

theorem placement (src : String) (cmds : List Param.Command) :
    ∃ n st, Placed F.state_initial_0 root cmds (origin src) n st := by
  obtain ⟨n,counter⟩ := initial_typed_state.allocation
  exact ⟨n,place (scope := root) (source := origin src)
    initial_typed_state counter caller_chain rfl cmds⟩

theorem initial (cfg : Input) (accepted : Param.accept src = some cmds)
    (input : Formal.Values F.state_initial_0.val vs) (small : vs.length ≤ 10^10) :
    Initial cfg src cmds vs := by
  obtain ⟨n,created,placed⟩ := placement src cmds
  have growth := placed.growth.trans (opened placed).layout.growth
  have live := input.later growth
  obtain ⟨j,post,ready,after,session,links⟩ :=
    concrete cfg accepted (opened_frame placed) (fn := WithStmt.pointer n)
      (WithStmt.pointer_clean _) (opened_slots placed) live small
  have same : j = n+2 := index_inj.mp
    (session.activation.counter.counter.symm.trans (opened_counter placed).counter)
  subst j
  exact ⟨n,created,placed,placed.allocated.mpr ⟨rfl,rfl⟩,_,post,ready,after,session,links,
    session.activation.result session.formatted⟩

theorem Session.changed (h : Session cfg st cx fn l vs src cmds n mid post ready after)
    (values : args.val = Formal.argv vs) :
    ¬Execution.Derives cfg (.expr st cx (invoke fn (code cmds) args) (F.out_void_1 st)) := by
  intro run
  have same := Catch.void_input
    (h.activation.phases.force run (h.activation.phases.invoke_eq values))
  have clock := (h.activation.footprint h.formatted).clock
  rw [← same] at clock
  have bad : n = n+2 := index_inj.mp (h.activation.counter.counter.symm.trans clock)
  omega

theorem omitted (cfg : Input) : Initial cfg Param.example [.reset true] [] :=
  initial cfg Param.parsed (by intro _ h; cases h) (by decide)

theorem repeated (cfg : Input) (x : Values.Number) :
    Initial cfg Param.mixed [.write true,.reset false,.write false,.reset true]
      [.object 21,.object 21,.primitive (.number x)] := by
  apply initial cfg Param.mixed_ok _ (by change 3 ≤ 10^10; decide)
  have live : Typed.Invariant.Value F.state_initial_0.val (.val (.object 21)) :=
    .object (initial_typed_state.builtin (by decide +kernel))
  intro v member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact live
  · exact live
  · exact .primitive (.number _)

end JsProof.JSCert.Source.Binding

#print axioms JsProof.JSCert.Source.Binding.placement
#print axioms JsProof.JSCert.Source.Binding.initial
#print axioms JsProof.JSCert.Source.Binding.Session.changed
#print axioms JsProof.JSCert.Source.Binding.omitted
#print axioms JsProof.JSCert.Source.Binding.repeated
