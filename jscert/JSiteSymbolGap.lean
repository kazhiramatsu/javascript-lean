import JSiteSymbolBlock
import JProofNumbers

/-!
A positive control at every admissible conversion and a negative control
for both derivation systems. The leaked location is quantified, so making
a larger initial heap does not remove the counterexample.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete Total Invariant ReferenceCases FaultCollision
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem represented : SiteModel.Rep .t_value exotic.val := by
  rw [rawExotic]
  exact .value _

theorem admissible {s : T} {v : E .t_value} (ok : Invariant.Value s v.val) :
    Safe (F.convert_value_to_boolean_1 v) := by
  obtain ⟨z,e⟩ := ok.raw
  apply total_convert_value_to_boolean_1 v ok.clean z e
  intro i hit
  rw [e,hit] at ok
  cases ok with
  | primitive p => cases p

theorem healthy (cfg : Input) {s : State} {c : Typed.Context} {v : E .t_value}
    (hs : s.val.ok = true) (hc : c.val.ok = true) (ok : Invariant.Value s.val v.val) :
    let b := F.convert_value_to_boolean_1 v
    let g := Judgment.expr s c (F.spec_to_boolean_1 v) (F.out_ter_2 s b)
    Checked cfg g ∧ Certified cfg g := by
  let b := F.convert_value_to_boolean_1 v
  have hb := (admissible ok).2
  have head : (F.spec_to_boolean_1 v).val = .node "spec_to_boolean" [v.val] :=
    node_eq (xs:=[v.val]) r864 (by simp [ok.clean])
  have hv := (total_prim_bool_1 _ hb).2
  have hw := (total_value_prim_1 _ hv).2
  have hr := (total_resvalue_value_1 _ hw).2
  have hn := (total_res_normal_1 _ hr).2
  have ho := (total_out_ter_2 _ _ hs hn).2
  have check : defined (.expr s c (F.spec_to_boolean_1 v) (F.out_ter_2 s b)) = true := by
    simp only [defined, Bool.and_eq_true]
    exact ⟨⟨⟨hs,hc⟩,by rw [head]; simp [T.ok,ok.clean]⟩,ho⟩
  exact ⟨.infer check (.useFamily11 (.red_spec_to_boolean s c v b rfl)) (by simp),
    .infer check (.useFamily11 (.red_spec_to_boolean s c v b rfl)) (by simp)⟩

theorem firstStep (cfg : Input) (s : State) (c : Typed.Context) (v : E .t_value)
    (clean : defined (.expr s c (request s) (finish s v)) = true) :
    let g := Judgment.expr s c (request s) (finish s v)
    FirstFault (Applies cfg) g (conversion s c) ∧
    FirstFault (Execution.Applies cfg) g (conversion s c) := by
  have left : Derives cfg (conversion s c) := .red_spec_to_boolean s c exotic predicate rfl
  have right : Execution.Derives cfg (conversion s c) := .red_spec_to_boolean s c exotic predicate rfl
  have one := (typed _ _).mp left
  have two := (executed _ _).mp right
  obtain ⟨nextOne,nextTwo⟩ := continuation cfg s c v
  have first := (typed _ _).mp nextOne
  have second := (executed _ _).mp nextTwo
  constructor
  · refine .child clean
      (.useFamily10 (.red_expr_lazy_op_1 s s c F.true_0 later exotic (failure s) _))
      ?_ (.head _) (.here one (visibleFailure s c))
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact one
    · exact first
  · refine .child clean
      (.useFamily10 (.red_expr_lazy_op_1 s s c F.true_0 later exotic (failure s) _))
      ?_ (.head _) (.here two (visibleFailure s c))
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl
    · exact two
    · exact second

theorem gap (cfg : Input) (i : Nat) (bound : Heap.capacity ≤ i) :
    let s := F.state_initial_0
    let g (o : Typed.Outcome) := Judgment.expr s initCtx (request s) o
    let bad := g (leak s i)
    defined bad = true ∧ Derives cfg bad ∧ Execution.Derives cfg bad ∧
      ¬ InputOK bad ∧ ¬ OutputOK bad ∧
      FirstFault (Applies cfg) bad (conversion s initCtx) ∧
      FirstFault (Execution.Applies cfg) bad (conversion s initCtx) ∧
      ∀ o, ¬ Checked cfg (g o) ∧ ¬ Certified cfg (g o) := by
  let s := F.state_initial_0
  have hs : StateOK s.val := initial_typed_state
  have eq := actual s hs.clean
  have clean : defined (.expr s initCtx (request s) (leak s i)) = true := by
    simp [defined,hs.clean,initCtx_ok,eq,literal,boolLiteral,rawLeak hs,T.ok,
      result,emptyLab,atom,asVal,loc,yes,flag]
  have steps := firstStep cfg s initCtx (F.value_object_1 (pointer i)) clean
  have pair := available cfg s initCtx (F.value_object_1 (pointer i))
  exact ⟨clean,pair.1,pair.2,notInput,fun h => notLive i bound h.2,steps.1,steps.2,
    fun _ => alwaysBlocked ⟨_,_,_,eq⟩⟩

end JsProof.JSCert.Typed.Inspection
