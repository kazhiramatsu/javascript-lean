import JPreservationGlobalSingle

/-!
These theorems concern the complete script judgment, including the
construction of its initial environment. They cover stateful effects,
throwing completions and the absence of finite derivations.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Global
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {l : Ptr} {key : Key}
  {s a b c p q t : T} {u : KeyText} {x : GetRequest} {r : Getter}
  {e : Expression} {o : Out}

variable {file : Prog} {strict : Bool}

theorem Single.input (h : Single file strict p) (o : Out) :
    InputOK (.javascript file o) := ⟨h.source.clean,h.source⟩

theorem Single.visits (bridge : Projects (Execution.Derives cfg)) (h : Single file strict p)
    (run : Execution.Derives cfg (.javascript file o)) :
    ∃ mid : Out, Runs cfg F.state_initial_0.val (entry strict).val p mid.val ∧
      Execution.Derives cfg (.prog F.state_initial_0 (entry strict)
        (F.prog_2_2 F.resvalue_empty_0 mid) o) :=
  visit bridge initial_typed_state (entry_context strict) h.ready
    ((h.begin_iff cfg).mp run) h.annotated

theorem Single.no_answer (bridge : Projects (Execution.Derives cfg)) (h : Single file strict p)
    (never : ∀ v, ¬Runs cfg F.state_initial_0.val (entry strict).val p v) :
    ¬Execution.Derives cfg (.javascript file o) := by
  intro run
  obtain ⟨mid,body,_⟩ := h.visits bridge run
  exact never mid.val body

theorem Single.result_iff (bridge : Projects (Execution.Derives cfg))
    (h : Single file strict p)
    (body : Effect cfg F.state_initial_0.val (entry strict).val p t q) :
    Execution.Derives cfg (.javascript file o) ↔ o.val = done t q :=
  (h.begin_iff cfg).trans (execution_iff bridge body h.annotated)

theorem Single.certified (bridge : Projects (Execution.Derives cfg))
    (h : Single file strict p)
    (body : Effect cfg F.state_initial_0.val (entry strict).val p t q)
    (run : Execution.Derives cfg (.javascript file o)) :
    Certified (.javascript file o) F.state_initial_0.val (entry strict).val t q := by
  have checked := certify bridge body h.annotated ((h.begin_iff cfg).mp run)
  exact ⟨h.input o,checked.output,checked.exact,checked.final,checked.context,checked.frame,checked.result⟩

theorem Single.executed (bridge : Projects (Execution.Derives cfg))
    (h : Single file strict p)
    (body : Effect cfg F.state_initial_0.val (entry strict).val p t q) :
    ∃ o, Execution.Derives cfg (.javascript file o) ∧
      Certified (.javascript file o) F.state_initial_0.val (entry strict).val t q := by
  let after : St := ⟨t,body.typed⟩
  let res : E .t_res := ⟨q,body.result.typed body.final⟩
  let out := F.out_ter_2 after res
  have run : Execution.Derives cfg (.javascript file out) :=
    (h.result_iff bridge body).mpr (emit body.final body.result)
  exact ⟨out,run,h.certified bridge body run⟩

theorem Single.unique {another : Out} (bridge : Projects (Execution.Derives cfg))
    (h : Single file strict p)
    (body : Effect cfg F.state_initial_0.val (entry strict).val p t q)
    (first : Execution.Derives cfg (.javascript file o))
    (second : Execution.Derives cfg (.javascript file another)) : o = another :=
  Subtype.ext (((h.result_iff bridge body).mp first).trans ((h.result_iff bridge body).mp second).symm)

end JsProof.JSCert.Typed.Invariant.Script.Global
