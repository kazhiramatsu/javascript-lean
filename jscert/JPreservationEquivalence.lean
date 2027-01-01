import JPreservationAgreement
import JPreservationComplete

/-!
For the input-defined segments, every admitted command has a unique
finite derivation result under either semantics. This theorem concerns
the local commands of the five-family relation, not arbitrary scripts.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

theorem reference_projects (cfg : Input) : Projects (Derives cfg) :=
  ⟨reference_trace,fun h => h.reference cfg⟩

theorem execution_projects (cfg : Input) : Projects (Execution.Derives cfg) :=
  ⟨execution_trace,fun h => h.execution cfg⟩

variable {s : E .t_state} {c : E .t_execution_ctx} {e t r v : T}
         {a : Ty} {j : Judgment}

theorem Segment.execution_iff (p : Segment s.val c.val a e t r)
    (hs : StateOK s.val) (hc : Context s.val c.val) (typed : Has .t_state t)
    (start : command j = .run s.val c.val a e) (cfg : Input) :
    Execution.Derives cfg j ↔ produced j = done t r :=
  p.characterize hs hc typed start (execution_projects cfg)

theorem Segment.equivalent (p : Segment s.val c.val a e t r)
    (hs : StateOK s.val) (hc : Context s.val c.val) (typed : Has .t_state t)
    (start : command j = .run s.val c.val a e) (cfg cfg' : Input) :
    Derives cfg j ↔ Execution.Derives cfg' j :=
  (p.characterize hs hc typed start (reference_projects cfg)).trans
    (p.execution_iff hs hc typed start cfg').symm

theorem Segment.exists_unique (p : Segment s.val c.val a e t r)
    (hs : StateOK s.val) (hc : Context s.val c.val) (typed : Has .t_state t) :
    ∃ j, command j = .run s.val c.val a e ∧ Paired j ∧ Certified j s.val c.val t r ∧
      ∀ j', command j' = command j → ∀ cfg,
        Derives cfg j' ∨ Execution.Derives cfg j' → j' = j := by
  obtain ⟨g,cmd,both⟩ := p.admits hs hc typed
  have verified := p.execution hs hc cmd (both.execution {})
  refine ⟨g,cmd,both,verified,?_⟩
  intro g' same cfg choice
  have derivation := choice.elim ((p.equivalent hs hc typed (same.trans cmd) cfg cfg).mp) id
  have out := (p.execution_iff hs hc typed (same.trans cmd) cfg).mp derivation
  exact judgment_ext same (out.trans verified.exact.symm)

theorem Fetch.equivalent (f : Fetch s.val c.val e v)
    (hs : StateOK s.val) (hc : Context s.val c.val) (safe : UniqueRaw v)
    (start : command j = .run s.val c.val (.request .t_value) e) (cfg cfg' : Input) :
    Derives cfg j ↔ Execution.Derives cfg' j :=
  (f.characterize hs hc safe start (reference_projects cfg)).trans
    (f.characterize hs hc safe start (execution_projects cfg')).symm


end JsProof.JSCert.Typed.Invariant.Window
