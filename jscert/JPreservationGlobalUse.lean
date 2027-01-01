import JPreservationGlobalLoop
import JPreservationEquivalence

/-! Full Execution theorems for single-statement global scripts. The
    examples quantify over both strictness flags, both literal guards,
    both loop bodies (empty or continue), and every proposed output.
    Nontermination here means exclusion of all finite rule trees. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {file : Prog} {strict : Bool} {body t r : T} {o : Out}

theorem script_iff (h : Single file strict body)
    (effect : Effect cfg F.state_initial_0.val (entry strict).val body t r) :
    Execution.Derives cfg (.javascript file o) ↔ o.val = done t r :=
  h.result_iff (execution_projects cfg) effect

theorem script_exists_unique (h : Single file strict body)
    (effect : Effect cfg F.state_initial_0.val (entry strict).val body t r) :
    ∃ out, Execution.Derives cfg (.javascript file out) ∧
      Certified (.javascript file out) F.state_initial_0.val (entry strict).val t r ∧
      ∀ o, Execution.Derives cfg (.javascript file o) → o = out := by
  have bridge := execution_projects cfg
  obtain ⟨out,run,cert⟩ := h.executed bridge effect
  exact ⟨out,run,cert,fun _ alt => h.unique bridge effect alt run⟩

theorem script_excludes (h : Single file strict body)
    (never : ∀ v, ¬Runs cfg F.state_initial_0.val (entry strict).val body v) :
    ¬Execution.Derives cfg (.javascript file o) :=
  h.no_answer (execution_projects cfg) never

theorem repeating_script (cfg : Input) (strict jump : Bool) (o : Out) :
    ¬Execution.Derives cfg (.javascript (loopFile strict true jump) o) := by
  have bridge := execution_projects cfg
  obtain ⟨_,_,never⟩ := Loop.repeating (st := F.state_initial_0) (cx := entry strict)
    bridge initial_typed_state (entry_context strict) jump
  exact (loop_entry strict true jump).no_answer bridge never

theorem idle_script (cfg : Input) (strict jump : Bool) (o : Out) :
    Execution.Derives cfg (.javascript (loopFile strict false jump) o) ↔
    o = F.out_void_1 F.state_initial_0 := by
  have bridge := execution_projects cfg
  have idle := Loop.idle (st := F.state_initial_0) (cx := entry strict)
    bridge initial_typed_state (entry_context strict) (block_source jump) (body_typed jump)
  rw [(loop_entry strict false jump).result_iff bridge idle]
  have result := void_result initial_typed_state
  exact ⟨fun eq => Subtype.ext (eq.trans result.symm),
    fun eq => (congrArg Subtype.val eq).trans result⟩

theorem finite_loop_iff (cfg : Input) (strict guard jump : Bool) (o : Out) :
    Execution.Derives cfg (.javascript (loopFile strict guard jump) o) ↔
      guard = false ∧ o = F.out_void_1 F.state_initial_0 := by
  cases guard
  · simpa only [true_and] using idle_script cfg strict jump o
  · exact ⟨fun h => False.elim (repeating_script cfg strict jump o h),fun h => by cases h.1⟩

theorem loop_analysis (cfg : Input) (strict guard jump : Bool) (o : Out) :
    InputOK (.javascript (loopFile strict guard jump) o) ∧
    Execution.Derives cfg (.expr F.state_initial_0 (entry strict)
      (invoke (prepare (loopFile strict guard jump))) (F.out_void_1 F.state_initial_0)) ∧
    (Execution.Derives cfg (.javascript (loopFile strict guard jump) o) ↔
      guard = false ∧ o = F.out_void_1 F.state_initial_0) := by
  have h := loop_entry strict guard jump
  exact ⟨h.input o,(h.bindings cfg).mpr rfl,finite_loop_iff cfg strict guard jump o⟩

end JsProof.JSCert.Typed.Invariant.Script.Global
