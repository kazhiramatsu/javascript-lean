import JPreservationGlobalBinding

/-! Both directions of script launch, from the actual javascript judgment
    to evaluation of the annotated program in the initial environment.
    No derivation height or candidate output is used as a premise. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}

variable {file prepared : Prog} {xprog : ExtProg}

def prepare (file : Prog) := F.add_infos_prog_2 F.strictness_false_0 file
def active (prepared : Prog) := F.execution_ctx_initial_1 (F.prog_intro_strictness_1 prepared)

theorem launch_phases (run : Execution.Derives cfg (.javascript file o)) :
    ∃ m : Out,
      Execution.Derives cfg (.expr F.state_initial_0 (active (prepare file)) (invoke (prepare file)) m) ∧
      Execution.Derives cfg (.prog F.state_initial_0 (active (prepare file))
        (F.javascript_1_2 m (prepare file)) o) := by
  cases run with
  | @infer _ xs rule children =>
    have first : Execution.Family00 cfg (.javascript file o) xs := by
      cases rule <;> first | assumption | (rename_i h; cases h)
    cases first with
    | red_javascript_intro st cx _ prepared _ receipt state program env =>
      subst st cx prepared
      exact ⟨receipt,children _ (.head _),children _ (.tail _ (.head _))⟩

theorem resumed (state : StateOK st.val) (run : Execution.Derives cfg (.prog st cx xprog o))
    (code : xprog.val = .node "javascript_1" [normalOut st.val emptyRV,prepared.val]) :
    Execution.Derives cfg (.prog st cx prepared o) := by
  rcases view run code with bypass | step
  · have observed : outAt xprog.val = present (normalOut st.val emptyRV) := by
      rw [code]
      rfl
    exact False.elim (bypass.normal observed state .empty)
  change Phase cfg st cx .start xprog o at step
  cases step with
  | resume t q _ next =>
    obtain ⟨after,rest⟩ := pair_args (unwrap r302 code).2
    have same : t = st := Subtype.ext (Catch.void_input after)
    have body : q = prepared := Subtype.ext rest
    subst t q
    exact next

theorem launch_iff (cfg : Input) (plain : Plain (prepare file).val)
    (root : Root (active (prepare file))) :
    Execution.Derives cfg (.javascript file o) ↔
      Execution.Derives cfg (.prog F.state_initial_0 (active (prepare file)) (prepare file) o) := by
  constructor
  · intro run
    obtain ⟨m,binding,continueRun⟩ := launch_phases run
    have same := (binding_iff cfg initial_scope root plain).mp binding
    subst m
    apply resumed initial_typed_state continueRun
    change op {} "javascript_1"
      [(F.out_void_1 F.state_initial_0).val,(prepare file).val] = _
    rw [void_result initial_typed_state]
    exact node_eq r302
      (both_ok (Outcome.clean (.terminated initial_typed_state (.normal .empty))) plain.clean)
  · intro run
    exact .red_javascript_intro F.state_initial_0 (active (prepare file)) file (prepare file) o
      (F.out_void_1 F.state_initial_0) rfl rfl rfl (binding_exists cfg initial_scope root plain)
      (.red_javascript_intro_1 _ _ _ _ _ run)

end JsProof.JSCert.Typed.Invariant.Script.Global
