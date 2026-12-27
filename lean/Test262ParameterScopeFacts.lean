import Test262ParameterScopeUpdates

/-!
These results do not use assertion outcomes. They predict the two probes'
values from the original lexical declarations and the two optional writes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ParameterScope
open Values Objects

variable {p : Program} {s : Store} {r : Report} {c : Capture}

theorem base_value (p : Program) : p.base.slot .global p.outer =
    some (some (.value (p.before.getD .undef))) := by
  change Defaults.lookup p.outer ((p.outer,some (Cell.value (p.before.getD .undef))) ::
    p.probes.map (fun name => (name,some (Cell.value .undef)))) = _
  rw [Defaults.lookup,ite_eq_left rfl]

theorem Prepared.initial_probes (entry : Prepared p s) (ok : p.valid = true)
    (init : p.initial = .probe c) (missing : p.supplied.getD .undef = .undef) :
    s.slot .global c.destination = some (some (c.cell parameters)) ∧
    s.slot .global p.outer = some (some (.value (p.before.getD .undef))) := by
  have ne := (Program.reserves ok ((Program.destinations ok).2 c init)).1
  obtain ⟨_,_,_,_,_,effects,rfl⟩ := entry
  rw [init,missing] at effects
  cases effects with
  | supplied defined => exact False.elim (defined rfl)
  | probe captured =>
    unfold Program.enter
    rw [initial_write captured]
    constructor
    · rw [Store.put_elsewhere _ (by decide : Region.global ≠ Region.variable),
        Store.put_elsewhere _ (by decide : Region.global ≠ Region.parameter),Store.put_here]
    · rw [Store.put_elsewhere _ (by decide : Region.global ≠ Region.variable),
        Store.put_elsewhere _ (by decide : Region.global ≠ Region.parameter),
        Store.put_distinct _ _ ne.symm]
      exact base_value p

theorem invoke_saved {s : Store} {capture : Capture} {chain : Chain} {v : Datum}
    (holding : s.slot .global capture.destination = some (some (capture.cell chain)))
    (observed : (Closure.mk chain capture.reference).invoke s = some v)
    (expected : Datum) :
    (Check.mk capture.destination true expected).actual s = some v := by
  have read : s.read capture.destination globals = some (capture.cell chain) :=
    read_iff.mpr ⟨_,.here holding,holding⟩
  unfold Check.actual
  change (s.read capture.destination globals >>= _) = _
  rw [read]
  exact observed

theorem Executed.body_prediction (ran : Executed p r) (ok : p.valid = true)
    (same : p.bodyProbe.reference = p.localName) (expected : Datum) :
    (Check.mk p.bodyProbe.destination true expected).actual r.final =
      some (p.later.getD p.localValue) := by
  apply invoke_saved (ran.saved_probe ok)
  rw [same]
  have found := ran.final_variable ok
  exact invoked_iff.mpr ⟨_,.here found,found⟩

theorem Executed.parameter_prediction (ran : Executed p r) (ok : p.valid = true)
    (init : p.initial = .probe c) (missing : p.supplied.getD .undef = .undef)
    (keep : c.destination ≠ p.bodyProbe.destination)
    (unbound : p.outer ≠ p.formal) (same : c.reference = p.outer) (expected : Datum) :
    (Check.mk c.destination true expected).actual r.final =
      some (p.after.getD (p.before.getD .undef)) := by
  obtain ⟨probe,outer⟩ := ran.setup.initial_probes ok init missing
  have ne := (Program.reserves ok ((Program.destinations ok).2 c init)).1
  have other := (Program.reserves ok (Program.destinations ok).1).1
  have holding : r.final.slot .global c.destination = some (some (c.cell parameters)) := by
    rw [ran.final_state,Store.patch_distinct _ _ ne,ran.other_global ok keep]
    exact probe
  have noParam : r.final.slot .parameter p.outer = none := by
    rw [ran.final_parameter ok]
    exact ran.setup.frames.2.2 _ unbound
  have current : r.final.slot .global p.outer =
      some (some (.value (p.after.getD (p.before.getD .undef)))) := by
    rw [ran.final_state]
    apply Store.patch_here
    rw [ran.other_global ok other.symm]
    exact outer
  apply invoke_saved holding
  rw [same]
  exact invoked_iff.mpr ⟨_,.parent noParam (.here current),current⟩

theorem Pass.activates {strict effective} (ok : Pass strict effective) :
    ∃ ts p r ticket, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
      Dispatch p.target p.supplied ticket ∧ p.resume = p.target.deferred ∧
      Executed p r ∧ AllObserved r.final p.checks ∧
      r.final.slot .variable p.localName = some (some (.value (p.later.getD p.localValue))) := by
  obtain ⟨ts,p,lexed,parsed,valid,r,ran,checked⟩ := ok
  obtain ⟨ticket,_,_,called,_⟩ := ran.setup
  exact ⟨ts,p,r,ticket,lexed,parsed,called,(Program.distinct valid).2.1,ran,checked,
    ran.final_variable valid⟩
end JsProof.Test262.ParameterScope
