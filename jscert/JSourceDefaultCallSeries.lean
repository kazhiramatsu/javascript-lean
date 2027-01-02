import JSourceDefaultCallChain
import JSourceDefaultCallInitial

/-!
Evaluate a sequence of strict calls with Flow binds and the same
receiver. Compare against the raw sequence of spec_call transitions.
Flow restores the original world and JSCert allocates three fresh
locations per call in addition to the original function object.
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
  {caller : Ctx} {n : Nat} {lex : Local.Path} {fresh mid post : St}
  {u t d l : T} {xs : List T}
  {ws : List Flow.Val} {recv' : E .t_value} {next : St} {u' : Flow.Val}
  {inputs : List (List Flow.Val)} {answers : List Flow.Val} {subject : Flow.Val}

def series (cmds : List Param.Command) (subject : Flow.Val) :
    List (List Flow.Val) → Flow.Action (List Flow.Val)
  | [] => Flow.Act.pure []
  | vs :: more =>
    Flow.Act.bind (Flow.call (Param.program cmds) "run" vs subject) fun v =>
      Flow.Act.bind (series cmds subject more) fun rest => Flow.Act.pure (v :: rest)

theorem series_run (cmds : List Param.Command) (subject : Flow.Val)
    (inputs : List (List Flow.Val)) (s : Flow.World) :
    Flow.Runs (Flow.system (Param.program cmds)) (series cmds subject inputs) s
      (.ok (inputs.map (Param.result cmds))) s := by
  induction inputs with
  | nil => exact .done
  | cons vs rest ih =>
    rw [series,List.map_cons]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,calling cmds vs subject s,
      Flow.Runs.bind_iff.mpr ⟨_,_,ih,.done⟩⟩

theorem series_iff (cmds : List Param.Command) (subject : Flow.Val)
    (inputs : List (List Flow.Val)) (s t : Flow.World) (q : Flow.Exit (List Flow.Val)) :
    Flow.Runs (Flow.system (Param.program cmds)) (series cmds subject inputs) s q t ↔
      q = .ok (inputs.map (Param.result cmds)) ∧ t = s := by
  have ran := series_run cmds subject inputs s
  exact ⟨fun h => h.deterministic ran,fun eq => by rw [eq.1,eq.2]; exact ran⟩

def Equivalent (cfg : Input) (fn : E .t_object_loc) (recv : E .t_value)
    (cmds : List Param.Command) (inputs : List (List Flow.Val)) (st after : St) :=
  ∃ subject, recv.val = .val subject ∧
    ∀ (caller : Ctx) (s t : Flow.World) (q : Flow.Exit (List Flow.Val)),
      Flow.Runs (Flow.system (Param.program cmds)) (series cmds subject inputs) s q t ↔
        ∃ answers, Calls cfg caller fn recv st inputs answers after ∧ q = .ok answers ∧ t = s

theorem compare (cfg : Input) (h : Entering.Ready st fn scope recv cmds source [])
    (counter : Allocation st.val n) (usable : Supported st.val inputs) :
    ∃ after : St, Allocation after.val (n + 3 * inputs.length) ∧ Later st.val after.val ∧
      Entering.Ready after fn scope recv cmds source [] ∧
      (∀ caller answers next, Calls cfg caller fn recv st inputs answers next ↔
        answers = inputs.map (Param.result cmds) ∧ next = after) ∧
      Equivalent cfg fn recv cmds inputs st after := by
  obtain ⟨after,alloc,later,ready,relation⟩ := chain cfg h counter usable
  obtain ⟨subject,same⟩ : ∃ v, recv.val = .val v := Stored.typed h.receiver.typed h.receiver.clean
  refine ⟨after,alloc,later,ready,relation,subject,same,?_⟩
  intro caller s t q
  rw [series_iff]
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,(relation _ _ _).mpr ⟨rfl,rfl⟩,rfl,rfl⟩
  · rintro ⟨answers,trace,rfl,rfl⟩
    exact ⟨congrArg Except.ok ((relation _ _ _).mp trace).1,rfl⟩

theorem from_source (cfg : Input) (accepted : Param.accept src = some cmds)
    (receiver : Invariant.Value F.state_initial_0.val recv.val)
    (usable : ∀ vs ∈ inputs, Formal.Values F.state_initial_0.val vs ∧ vs.length ≤ 10^10) :
    Flow.ModuleResult src (Param.program cmds) [Param.contract (Param.form cmds)] ∧
      ∃ n st after, Binding.Placed F.state_initial_0 Binding.root cmds (Binding.origin src) n st ∧
        Allocation after.val (n+1 + 3 * inputs.length) ∧
        Entering.Ready after (WithStmt.pointer n) Binding.root recv cmds (Binding.origin src) [] ∧
        (∀ caller answers next, Calls cfg caller (WithStmt.pointer n) recv st inputs answers next ↔
          answers = inputs.map (Param.result cmds) ∧ next = after) ∧
        Equivalent cfg (WithStmt.pointer n) recv cmds inputs st after := by
  obtain ⟨n,st,placed⟩ := Binding.placement src cmds
  have can := Entering.placed (vs := []) placed receiver (by intro _ h; cases h) (by decide)
  have support : Supported st.val inputs := by
    intro vs mem
    obtain ⟨ok,small⟩ := usable vs mem
    exact ⟨ok.later placed.growth,ArgObject.decimal small⟩
  obtain ⟨after,clock,_,next,trace,agrees⟩ := compare cfg can placed.next support
  exact ⟨(Param.contract_iff accepted _).mpr rfl,n,st,after,placed,clock,next,trace,agrees⟩

end JsProof.JSCert.Source.DefaultCall

#print axioms JsProof.JSCert.Source.DefaultCall.series_run
#print axioms JsProof.JSCert.Source.DefaultCall.series_iff
#print axioms JsProof.JSCert.Source.DefaultCall.compare
#print axioms JsProof.JSCert.Source.DefaultCall.from_source
