import JPreservation
import JCounterExamples

/-!
The unrestricted reference family for Boolean.prototype.toString accepts
a clean but dangling return. This concerns an actual typed intermediate
judgment. No reachability claim from an arbitrary source file is made.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

open ReferenceCases
variable {s v r o : T} {i : Nat}

private theorem as_location (eq : asVal v = loc i) : v = loc i := by
  cases v <;> first | exact eq | cases eq

private theorem Normal.target (h : Normal s v) (eq : asVal v = loc i) :
    IsObj (getObj s (loc i)) := by
  have atLoc := as_location eq
  cases h with
  | value h => exact Value.location (atLoc ▸ h)
  | empty => cases atLoc
  | reference ref => cases ref <;> cases atLoc

theorem Result.target (h : Result s r) (eq : r.atN 1 = loc i) :
    IsObj (getObj s (loc i)) := by
  cases h with
  | normal n => exact n.target eq
  | raised v | returned v => exact (Normal.value v).target eq
  | stopped v _ | continued v _ =>
    rcases v with rfl | value
    · cases eq
    · exact (Normal.value value).target eq

theorem Outcome.target (h : Outcome o) (eq : (o.atN 1).atN 1 = loc i) :
    IsObj (getObj (o.atN 0) (loc i)) := by
  cases h with
  | diverged => cases eq
  | terminated _ result => exact result.target eq

namespace BooleanCall

def leaked (s : State) := finish s (F.value_object_1 ⟨loc capacity,.objectId capacity⟩)

theorem leaked_eq {s : State} (hs : StateOK s.val) :
    (leaked s).val = .node "out_ter" [s.val,result "normal" (loc capacity)] := by
  apply rawFinish s hs.clean _ (.object capacity)
  change op {} "value_object" [loc capacity] = _
  exact compute_eq r1015 (by simp [loc,T.ok]) rfl

theorem valid_input {s : State} {c : Typed.Context} (hs : StateOK s.val)
    (hc : Context s.val c.val) (o : Typed.Outcome) :
    InputOK (.expr s c booleanCall o) := by
  apply entered hs hc
  have raw : booleanCall.val = .node "spec_call_prealloc" [loc 9,yes,nilV] := by
    change op {} "spec_call_prealloc"
      [F.prealloc_bool_proto_to_string_0.val,truthValue.val,(@F.nil_0 .t_value).val] = _
    have hv : truthValue.val = yes := flagValue true
    rw [hv,show F.prealloc_bool_proto_to_string_0.val = loc 9 from rfl,
      show (@F.nil_0 .t_value).val = nilV from rfl]
    exact node_eq r655 (by simp [loc,yes,flag,nilV,atom,T.ok])
  rw [raw]
  exact .node (.group20 .spec_call_prealloc_3) r655
    (.args (.pre (by decide) (hs.builtin (by decide)))
      (.args (.answer (.value (.primitive (.boolean true)))) (.args .nil .noArgs)))

theorem reference_failure (cfg : Input) :
    let j := Judgment.expr F.state_initial_0 initCtx booleanCall (leaked F.state_initial_0)
    InputOK j ∧ Checked cfg j ∧ ¬ OutputOK j := by
  have hc : Context F.state_initial_0.val initCtx.val :=
    initial_typed_context (v := false) (b := F.false_0) rfl
  have leak := leaked_eq initial_typed_state
  refine ⟨valid_input initial_typed_state hc _,booleanArbitrary _ _ _
    initial_typed_state.clean initCtx_ok _ ?_,?_⟩
  · rw [leak]
    simp [T.ok,initial_typed_state.clean,result,emptyLab,atom,loc,asVal]
  · intro ok
    have h : Outcome (leaked F.state_initial_0).val := ok.2
    rw [leak,state_projection] at h
    have live : IsObj (getObj initial (loc capacity)) := h.target (i := capacity) rfl
    obtain ⟨n,lt,eq⟩ := (allocated_iff _).mp live
    exact Nat.ne_of_lt lt (loc_inj.mp eq).symm

theorem no_general_preservation (cfg : Input) :
    ¬ (∀ j, Derives cfg j → InputOK j → OutputOK j) := by
  obtain ⟨input,checked,bad⟩ := reference_failure cfg
  exact fun h => bad (h _ checked.forget input)

theorem execution_result (cfg : Input) {s : State} {c : Typed.Context}
    (hs : StateOK s.val) (hc : Context s.val c.val) :
    ∃ o, InputOK (.expr s c booleanCall o) ∧ Execution.Derives cfg (.expr s c booleanCall o) ∧
      OutputOK (.expr s c booleanCall o) ∧ o.val = .node "out_ter" [s.val,result "normal" (text "true")] := by
  obtain ⟨o,d,layout⟩ := booleanResult cfg s c hs.clean
  have out : Outcome o.val := by
    rw [layout]
    apply Outcome.terminated hs
    apply Result.normal
    apply Normal.value
    apply Value.primitive
    change Primitive (units [116,114,117,101])
    apply Primitive.string
    exact ⟨by intro n mem; simp at mem; omega, by decide⟩
  exact ⟨o,valid_input hs hc _,d,⟨out.clean,out⟩,layout⟩

end BooleanCall

end JsProof.JSCert.Typed.Invariant
