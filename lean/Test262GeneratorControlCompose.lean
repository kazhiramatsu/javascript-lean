import Test262GeneratorControlFlow

/-!
Composition laws for all hosts. A finally is deferred while its protected computation is suspended. On termination it inherits the current store, and its own normal completion restores the pending completion after all cleanup effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

variable {χ S : Type} {host : Host χ S} {body : Flow χ} {h t u : S}
  {v : V} {k : Request → Flow χ} {prior : Exit} {es : Events χ}

theorem Trace.suspended (tr : Trace host body h ⟨.suspended v k,t,es⟩)
    (after : Exit → Flow χ) :
    Trace host (body.onExit after) h
      ⟨.suspended v (fun q => (k q).onExit after),t,es⟩ := by
  generalize eq : Receipt.mk (.suspended v k) t es = r at tr
  induction tr generalizing es with
  | stop => cases eq
  | pause => cases eq; exact .pause
  | @step s op x a out next ran _ ih =>
    cases out with
    | mk result st events =>
      cases eq
      exact Trace.step (k := fun y => (next y).onExit after) ran (ih rfl)

theorem Trace.chain (tr : Trace host body h ⟨.stopped prior,t,es⟩)
    {after : Exit → Flow χ} {out} (done : Trace host (after prior) t out) :
    Trace host (body.onExit after) h ⟨out.outcome,out.state,es ++ out.events⟩ := by
  generalize eq : Receipt.mk (.stopped prior) t es = r at tr
  induction tr generalizing es with
  | stop => cases eq; exact done
  | pause => cases eq
  | @step s op x a out' next ran _ ih =>
    cases out' with
    | mk result st events =>
      cases eq
      exact Trace.step (k := fun y => (next y).onExit after) ran (ih rfl)

theorem deferred (tr : Trace host body h ⟨.suspended v k,t,es⟩)
    (handler : Option (V → Flow χ)) (cleanup : Flow χ) :
    Trace host (body.protect handler cleanup) h
      ⟨.suspended v (fun q => (k q).protect handler cleanup),t,es⟩ :=
  tr.suspended _

theorem cleanup_suspended (tr : Trace host body h ⟨.suspended v k,t,es⟩)
    (pending : Exit) : Trace host (body.cleanup pending) h
      ⟨.suspended v (fun q => (k q).cleanup pending),t,es⟩ :=
  tr.suspended _

theorem cleanup_preserves (tr : Trace host body h ⟨.stopped .normal,t,es⟩)
    (pending : Exit) :
    Trace host (body.cleanup pending) h ⟨.stopped pending,t,es⟩ := by
  have result := tr.chain (after := fun e => .stop (pending.overrideBy e)) Trace.stop
  rw [List.append_nil] at result
  exact result

theorem cleanup_replaces (tr : Trace host body h ⟨.stopped prior,t,es⟩)
    (pending : Exit) (abrupt : prior ≠ .normal) :
    Trace host (body.cleanup pending) h ⟨.stopped prior,t,es⟩ := by
  have result := tr.chain (after := fun e => .stop (pending.overrideBy e)) Trace.stop
  rw [List.append_nil] at result
  cases prior with
  | normal => exact False.elim (abrupt rfl)
  | _ => exact result

theorem caught {e : V} {catcher : V → Flow χ} {cleanup : Flow χ} {out}
    (tr : Trace host body h ⟨.stopped (.thrown e),t,es⟩)
    (ran : Trace host ((catcher e).onExit cleanup.cleanup) t out) :
    Trace host (body.protect (some catcher) cleanup) h
      ⟨out.outcome,out.state,es ++ out.events⟩ :=
  tr.chain (after := fun r => (Flow.caught (some catcher) r).onExit cleanup.cleanup) ran

theorem return_skips_catch {handler : Option (V → Flow χ)} {cleanup : Flow χ} {out}
    (tr : Trace host body h ⟨.stopped (.returned v),t,es⟩)
    (ran : Trace host (cleanup.cleanup (.returned v)) t out) :
    Trace host (body.protect handler cleanup) h ⟨out.outcome,out.state,es ++ out.events⟩ := by
  cases handler with
  | none => exact tr.chain (after := fun r => (Flow.caught none r).onExit cleanup.cleanup) ran
  | some f => exact tr.chain (after := fun r => (Flow.caught (some f) r).onExit cleanup.cleanup) ran

theorem cleanup_yield (pending : Exit) (x : V) :
    (Flow.yieldValue x : Flow χ).cleanup pending =
      .pause x (fun q => (Flow.stop (injected q)).cleanup pending) := rfl

theorem cleanup_next (pending : Exit) (x : V) :
    (Flow.stop (χ := χ) (injected ⟨.next,x⟩)).cleanup pending = .stop pending := rfl

theorem cleanup_return (pending : Exit) (x : V) :
    (Flow.stop (χ := χ) (injected ⟨.leave,x⟩)).cleanup pending = .stop (.returned x) := rfl

theorem cleanup_throw (pending : Exit) (x : V) :
    (Flow.stop (χ := χ) (injected ⟨.raise,x⟩)).cleanup pending = .stop (.thrown x) := rfl
end JsProof.Test262.GeneratorControl
