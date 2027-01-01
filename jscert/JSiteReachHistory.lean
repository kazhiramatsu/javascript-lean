import JSiteReachBranches
import JExecutionIntro

/-!
An accepted intermediate return may forward a previously supplied
store. This is a boundary of the InputOK relation, not evidence of a
source program producing inconsistent stores. Both stores are safe and
the answer is well formed. No internal fault is involved.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

def Branch.cx := F.execution_ctx_initial_1 F.false_0

def Branch.value : E .t_value := F.value_prim_1 F.undef_0

def Branch.saved := F.ret_2 Branch.right Branch.value

def Branch.opcode := F.stat_return_1_1 Branch.saved

def Branch.output := F.out_ter_2 Branch.right (F.res_return_1 Branch.value)

def Branch.goal := Judgment.stat Branch.left Branch.cx Branch.opcode Branch.output

theorem Branch.receiver : Invariant.Context Branch.before Branch.cx.val := by
  have root : Invariant.Context initial Branch.cx.val := by
    unfold Branch.cx
    have flag : F.false_0.val = no := compute_eq (k:="false") (xs:=[]) r286 rfl rfl
    rw [projection (v:=false) (b:=F.false_0) flag]
    exact initial_context false
  exact root.later ((env_frame allocation_start _).later initial_state)

theorem Branch.valueEq : Branch.value.val = undef := by
  have prim : F.undef_0.val = undef := compute_eq (k:="undef") (xs:=[]) r1012 rfl rfl
  change op {} "value_prim" [F.undef_0.val] = _
  rw [prim]
  exact compute_eq r1016 (by simp [T.ok,undef]) rfl

theorem Branch.returnEq : (F.res_return_1 Branch.value).val = result "return" undef := by
  have v : (F.resvalue_value_1 Branch.value).val = undef := by
    change op {} "resvalue_value" [Branch.value.val] = _
    rw [Branch.valueEq]
    exact compute_eq r485 (by simp [T.ok,undef]) rfl
  change op {} "res_return" [(F.resvalue_value_1 Branch.value).val] = _
  rw [v]
  exact compute_eq r474 (by simp [T.ok,undef]) rfl

theorem Branch.savedEq :
    Branch.saved.val = .node "specret_val" [Branch.after,undef] := by
  change op {} "ret" [Branch.after,Branch.value.val] = _
  rw [Branch.valueEq]
  exact compute_eq r486 (by simp [undef,T.ok,Branch.afterOK.clean]) rfl

theorem Branch.opcodeEq :
    Branch.opcode.val = .node "stat_return_1" [.node "specret_val" [Branch.after,undef]] := by
  change op {} "stat_return_1" [Branch.saved.val] = _
  rw [Branch.savedEq]
  exact node_eq r937 (by simp [T.ok,undef,Branch.afterOK.clean])

theorem Branch.outputEq :
    Branch.output.val = .node "out_ter" [Branch.after,result "return" undef] := by
  change op {} "out_ter" [Branch.after,(F.res_return_1 Branch.value).val] = _
  rw [Branch.returnEq]
  have clean : (result "return" undef).ok = true := by simp [T.ok,result,undef,emptyLab,atom,asVal]
  exact compute_eq r379 (by simp [Branch.afterOK.clean,clean]) rfl

theorem Branch.input : InputOK Branch.goal := by
  have clean : Branch.opcode.val.ok = true := by
    rw [Branch.opcodeEq]
    simp [T.ok,Branch.afterOK.clean,undef]
  refine ⟨Branch.beforeOK,Branch.receiver,Branch.receiver.clean Branch.beforeOK,clean,?_⟩
  change Invariant.Code Branch.before .t_ext_stat Branch.opcode.val
  rw [Branch.opcodeEq]
  exact .node (.group29 .stat_return_1_1) r937
    (.args (.reply (.returned Branch.afterOK (.value (.primitive .undef))) Branch.later) .noArgs)

theorem Branch.outputOK : OutputOK Branch.goal := by
  change Branch.output.val.ok = true ∧ Invariant.Outcome Branch.output.val
  rw [Branch.outputEq]
  have done : Invariant.Outcome (.node "out_ter" [Branch.after,result "return" undef]) :=
    .terminated Branch.afterOK (.returned (.primitive .undef))
  exact ⟨done.clean,done⟩

theorem Branch.derived (cfg : Input) : Execution.Derives cfg Branch.goal :=
  Execution.Derives.red_stat_return_1 Branch.left Branch.right Branch.cx Branch.value

theorem Branch.finished (cfg : Input) : Seen cfg Branch.goal Branch.after := by
  apply Seen.finished (Branch.derived cfg)
  change Carries false Branch.output.val Branch.after
  rw [Branch.outputEq]
  exact .terminal

theorem Branch.incompatible :
    ¬ Compatible (initialState Branch.goal) (Routing.payload Branch.goal) := by
  intro h
  change Compatible Branch.before Branch.opcode.val at h
  rw [Branch.opcodeEq] at h
  exact Branch.changed (h _ .self _ _ _ marker937.1 _ .returned)

theorem Branch.counterexample (cfg : Input) (table : NoSymbols.Tables cfg) :
    InputOK Branch.goal ∧ Execution.Derives cfg Branch.goal ∧
    Inspection.Certified cfg Branch.goal ∧ OutputOK Branch.goal ∧
    Seen cfg Branch.goal Branch.after ∧ ¬ Editing (Watch.all Branch.before) Branch.after :=
  ⟨Branch.input,Branch.derived cfg,(closed table Branch.input (Branch.derived cfg)).1,
    Branch.outputOK,Branch.finished cfg,Branch.changed⟩

end JsProof.JSCert.Typed.Reach
