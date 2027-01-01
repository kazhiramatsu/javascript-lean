import JPreservationCanonicalExample
import JPreservationEquivalence

/-!
Unconditional typed-slot versions of the existing agreement, guard
and recovery interfaces. The assumptions concern entry states, values
and the supplied subcomputations. Neither a conjectured answer nor a
bound on the magnitude of Numbers is an input.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {st : St} {cx : Ctx} {e v : T} {j : Judgment}

theorem Window.Fetch.equivalent_all (f : Fetch st.val cx.val e v)
    (hs : StateOK st.val) (hc : Context st.val cx.val)
    (start : command j = .run st.val cx.val (.request .t_value) e) (cfg cfg' : Input) :
    Derives cfg j ↔ Execution.Derives cfg' j :=
  (f.characterize_all hs hc start (reference_projects cfg)).trans
    (f.characterize_all hs hc start (execution_projects cfg')).symm

theorem Window.Fetch.exists_unique (f : Fetch st.val cx.val e v)
    (hs : StateOK st.val) (hc : Context st.val cx.val) :
    ∃ j, command j = .run st.val cx.val (.request .t_value) e ∧
      Paired j ∧ InputOK j ∧ OutputOK j ∧ produced j = answer st.val v ∧
      ∀ j', command j' = command j → ∀ cfg, Derives cfg j' ∨ Execution.Derives cfg j' → j' = j := by
  obtain ⟨g,cmd,expected,both⟩ := f.exists_exact hs hc
  obtain ⟨input,output,_⟩ := f.exact_all hs hc cmd ((execution_projects {}).trace (both.execution {}))
  refine ⟨g,cmd,both,input,output,expected,?_⟩
  intro g' same cfg choice
  have trace := choice.elim (reference_projects cfg).trace (execution_projects cfg).trace
  have reply := (f.exact_all hs hc (same.trans cmd) trace).2.2
  exact judgment_ext same (reply.trans expected.symm)

theorem Branch.condition_all (cfg : Input) (state : StateOK st.val) (context : Context st.val cx.val)
    (expr : Atom cx.val e v) : Test cfg st.val cx.val e st.val (truth v) :=
  atomic_all expr state context (execution_projects cfg)

theorem Branch.condition_agreement {p : Expr} {r : Receipt}
    (a : Atom cx.val p.val v) (hs : StateOK st.val) (hc : Context st.val cx.val)
    (cfg cfg' : Input) :
    Derives cfg (.spec st cx (testInput p) r) ↔ Execution.Derives cfg' (.spec st cx (testInput p) r) :=
  (atom_iff_all a hs hc (reference_projects cfg)).trans
    (atom_iff_all a hs hc (execution_projects cfg')).symm

open Total.Heap in
theorem Catch.recover_all (cfg : Input) {s c body t k p u q f w r : T} {n : Nat}
    (first : Effect cfg s c body t (result "throw" v))
    (alloc : Allocation t n) (key : Name k) (hv : Value t v)
    (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q)
    (cleanup : Tail cfg u c q f w r) :
    Effect cfg s c (recover body k p f) w r :=
  compose (execution_projects cfg) first alloc key hv (all_canonical v) handler cleanup

end JsProof.JSCert.Typed.Invariant
