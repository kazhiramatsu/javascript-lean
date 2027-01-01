import JSiteMachine
import JSiteOpenIntro
import JSiteSymbolGap

/-!
Positive and negative controls for the same lazy-operator rule.
The positive case opens a hole for the actual ToBoolean judgment, plugs
it, and schedules a list containing a repeated occurrence. The negative
case has a defined root but is blocked on posting its first child.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete Total ReferenceCases Invariant FaultCollision
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

def branch (s : State) (c : Typed.Context) :=
  Judgment.expr s c (F.spec_to_boolean_1 truthValue) (answer s true)

def short (s : State) (c : Typed.Context) :=
  Judgment.expr s c (F.expr_lazy_op_1_3 F.true_0 (F.ret_2 s truthValue) later) (answer s true)

theorem branch_part (cfg : Input) {s : State} {c : Typed.Context}
    (hs : s.val.ok = true) (hc : c.val.ok = true) :
    Open cfg (fun _ => False) (branch s c) := by
  have truth : truthValue.val = yes := flagValue true
  have right : F.true_0 = F.convert_value_to_boolean_1 truthValue := by
    apply Subtype.ext
    change yes = op {} "convert_value_to_boolean" [truthValue.val]
    rw [truth]
    exact (compute_eq (k:="convert_value_to_boolean") (xs:=[yes]) (v:=yes) r154
      (by simp [yes,flag,T.ok]) rfl).symm
  have head : (F.spec_to_boolean_1 truthValue).val = .node "spec_to_boolean" [truthValue.val] :=
    node_eq (xs:=[truthValue.val]) r864 (by simp [truth,yes,flag,T.ok])
  apply Open.red_spec_to_boolean s c truthValue F.true_0 right
  change defined (branch s c) = true
  simp [defined,branch,hs,hc,head,truth,yes,flag,T.ok,answerOk s hs]

theorem short_part (cfg : Input) {s : State} {c : Typed.Context}
    (hs : s.val.ok = true) (hc : c.val.ok = true) :
    Open cfg (fun j => j = branch s c) (short s c) := by
  let v := truthValue
  let o := answer s true
  let r := F.ret_2 s v
  have truth : v.val = yes := flagValue true
  have good : v.val.ok = true := by simp [truth,yes,flag,T.ok]
  have result : r.val.ok = true := (total_ret_2 _ _ hs good).2
  have arg : later.val.ok = true := by simp [literal,boolLiteral,flag,T.ok]
  have ready : o.val.ok = true := answerOk _ hs true
  have root : (F.expr_lazy_op_1_3 F.true_0 r later).val = .node "expr_lazy_op_1" [yes,r.val,later.val] :=
    node_eq (xs:=[yes,r.val,later.val]) r253 (by simp [arg,result,yes,flag,T.ok])
  have second : (F.expr_lazy_op_2_4 F.true_0 v o later).val =
      .node "expr_lazy_op_2" [yes,v.val,o.val,later.val] :=
    node_eq (xs:=[yes,v.val,o.val,later.val]) r254 (by simp [arg,good,ready,yes,flag,T.ok])
  apply Open.red_expr_lazy_op_1 s s c F.true_0 later v o o
  · change defined (.expr s c (F.expr_lazy_op_1_3 F.true_0 r later) o) = true
    simp [defined,hs,hc,ready,root,yes,flag,T.ok,result,arg]
  · exact .hole (branch_part cfg hs hc).definedGoal rfl
  · apply Open.red_expr_lazy_op_2_first s s c F.true_0 F.true_0 later v rfl
    change defined (.expr s c (F.expr_lazy_op_2_4 F.true_0 v o later) o) = true
    simp [defined,hs,hc,ready,second,yes,flag,T.ok,good,arg]

theorem stitched (cfg : Input) {s : State} {c : Typed.Context}
    (hs : s.val.ok = true) (hc : c.val.ok = true) :
    let g := short s c
    let b := branch s c
    Certified cfg g ∧ Execution.Open cfg (fun _ => False) g ∧
    Steps cfg (fun _ => False) [g,b,g] [] := by
  have left := branch_part cfg hs hc
  have use := short_part cfg hs hc
  have solved : Open cfg (fun _ => False) (short s c) :=
    use.plug (fun _ h => h.symm ▸ left)
  have projection : Execution.Open cfg (fun _ => False) (short s c) :=
    use.plug_raw (fun _ _ h => h.symm ▸ left)
  have d := Open.close_iff.mp solved
  refine ⟨d,projection,closed_many_iff.mpr ?_⟩
  intro j mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact d
  · exact Open.close_iff.mp left
  · exact d

theorem initial_short (cfg : Input) :
    Certified cfg (short F.state_initial_0 initCtx) ∧
    Steps cfg (fun _ => False) [short F.state_initial_0 initCtx] [] := by
  have d := (stitched cfg (s:=F.state_initial_0) (c:=initCtx)
    initial_typed_state.clean initCtx_ok).1
  exact ⟨d,closed_machine_iff.mpr d⟩

theorem bad_step (cfg : Input) (p : Needs) (s : State) (c : Typed.Context)
    (v : E .t_value) (rest : List Judgment) :
    let g := Judgment.expr s c (request s) (finish s v)
    let xs := conversion s c :: .expr s c (next s) (finish s v) :: rest
    Execution.Step cfg p (g :: rest) xs ∧ ¬ Step cfg p (g :: rest) xs := by
  constructor
  · exact .expand (.useFamily10 (.red_expr_lazy_op_1 s s c F.true_0 later exotic (failure s) _))
  · intro bad
    exact Bool.false_ne_true ((visibleFailure s c).symm.trans (bad.after _ (.head _)))

theorem bad_machine (cfg : Input) (i : Nat) (bound : Heap.capacity ≤ i) :
    let s := F.state_initial_0
    let g := Judgment.expr s initCtx (request s) (leak s i)
    defined g = true ∧ Execution.Steps cfg (fun _ => False) [g] [] ∧
      ¬ Steps cfg (fun _ => False) [g] [] ∧
      ¬ Open cfg (fun _ => False) g := by
  obtain ⟨ok,_,run,_,_,_,_,stop⟩ := gap cfg i bound
  exact ⟨ok,Execution.closed_machine_iff.mpr run,
    fun machine => (stop _).2 (closed_machine_iff.mp machine),
    fun proof => (stop _).2 (Open.close_iff.mp proof)⟩

end JsProof.JSCert.Typed.Inspection
