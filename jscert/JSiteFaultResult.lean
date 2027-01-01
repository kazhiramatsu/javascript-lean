import JSiteFaultExecution

/-!
A well-formed intermediate input can have a clean raw output referring
to a location outside the initial heap. The counterexample is for the
reference relation. It does not start at a source program.
-/

namespace JsProof.JSCert.Typed.FaultCollision
open Concrete Total Total.Heap Invariant ReferenceCases
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem resultObject {s r : T} {i : Nat} (hr : Invariant.Result s r) (atObj : r.atN 1 = loc i) :
    IsObj (getObj s (loc i)) := by
  have locOf {v : T} (eq : asVal v = loc i) : v = loc i := by
    cases v <;> first | exact eq | cases eq
  have live {v : T} (normal : Invariant.Normal s v) (eq : asVal v = loc i) : IsObj (getObj s (loc i)) := by
    have hit := locOf eq
    cases normal with
    | value value => exact Value.location (hit ▸ value)
    | empty => cases hit
    | reference ref => cases ref <;> cases hit
  cases hr with
  | normal n => exact live n atObj
  | raised h | returned h => exact live (.value h) atObj
  | stopped h _ | continued h _ =>
    rcases h with rfl|v
    · cases atObj
    · exact live (.value v) atObj

theorem notLive (i : Nat) (bound : capacity ≤ i) : ¬Invariant.Outcome (leak F.state_initial_0 i).val := by
  intro outcome
  have need {o : T} (ok : Invariant.Outcome o) (atObj : (o.atN 1).atN 1 = loc i) :
      IsObj (getObj (o.atN 0) (loc i)) := by
    cases ok with
    | diverged => cases atObj
    | terminated _ result => exact resultObject result atObj
  rw [rawLeak initial_typed_state, state_projection] at outcome
  have live : IsObj (getObj initial (loc i)) := need outcome rfl
  obtain ⟨j,lt,eq⟩ := (allocated_iff _).mp live
  obtain rfl := loc_inj.mp eq
  exact Nat.not_lt_of_ge bound lt

theorem observed (cfg : Input) (i : Nat) (bound : capacity ≤ i) :
    let s := F.state_initial_0
    let j (e : E .t_ext_expr) := Judgment.expr s initCtx e (leak s i)
    ∀ e ∈ [get s,set s], InputOK (j e) ∧ defined (j e) = true ∧
      Typed.Derives cfg (j e) ∧ ¬ OutputOK (j e) := by
  dsimp only
  intro e member
  have hs := initial_typed_state
  have hc : Invariant.Context F.state_initial_0.val initCtx.val :=
    initial_typed_context (v:=false) (b:=F.false_0) rfl
  have ok := input hs hc
  have derived := both (cfg:=cfg) (c:=initCtx) inspect i
  have casesIn : Invariant.At F.state_initial_0.val initCtx.val .t_ext_expr e.val ∧
      Typed.Derives cfg (.expr F.state_initial_0 initCtx e (leak F.state_initial_0 i)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact ⟨ok.1,derived.1⟩
    · exact ⟨ok.2,derived.2⟩
  refine ⟨casesIn.1,?_,casesIn.2,fun ok => notLive i bound ok.2⟩
  simp [defined,hs.clean,initCtx_ok,casesIn.1.cleanCode,rawLeak hs,T.ok,result,emptyLab,atom,asVal,loc]

end JsProof.JSCert.Typed.FaultCollision
