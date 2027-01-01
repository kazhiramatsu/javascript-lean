import FlowGeneratorControlVisit
import Test262GeneratorControlCompose

/-! VM traces for protected blocks. The emitted events stop at the
first suspension. A handler or cleanup resumes with the exact store
left by the preceding phase, including changes to the outer frame. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.GeneratorControlComposition
open GeneratorControl (V Host Events Receipt End Request Exit)
open Flow (Runs Visits)
open Flow.Linear (Code Projection effect)

variable {S W χ : Type} {host : Host χ S} {ops : χ → Code S V}
  {l : Projection S W} {body : Body χ} {w : W} {t : S}
  {v : V} {k : Request → Body χ} {prior : Exit} {es : Events χ}

theorem Fits.deferred (fit : Fits host ops)
    (tr : Segment l ops body w ⟨.suspended v k,t,es⟩)
    (handler : Option (V → Body χ)) (cleanup : Body χ) :
    Segment l ops (body.protect handler cleanup) w
      ⟨.suspended v (fun q => (k q).protect handler cleanup),t,es⟩ :=
  fit.segment.mpr (GeneratorControl.deferred (fit.segment.mp tr) handler cleanup)

theorem Fits.suspended (fit : Fits host ops)
    (tr : Segment l ops body w ⟨.suspended v k,t,es⟩) (pending : Exit) :
    Segment l ops (body.cleanup pending) w
      ⟨.suspended v (fun q => (k q).cleanup pending),t,es⟩ :=
  fit.segment.mpr (GeneratorControl.cleanup_suspended (fit.segment.mp tr) pending)

theorem Fits.preserves (fit : Fits host ops)
    (tr : Segment l ops body w ⟨.stopped .normal,t,es⟩) (pending : Exit) :
    Segment l ops (body.cleanup pending) w ⟨.stopped pending,t,es⟩ :=
  fit.segment.mpr (GeneratorControl.cleanup_preserves (fit.segment.mp tr) pending)

theorem Fits.replaces (fit : Fits host ops)
    (tr : Segment l ops body w ⟨.stopped prior,t,es⟩)
    (pending : Exit) (abrupt : prior ≠ .normal) :
    Segment l ops (body.cleanup pending) w ⟨.stopped prior,t,es⟩ :=
  fit.segment.mpr (GeneratorControl.cleanup_replaces (fit.segment.mp tr) pending abrupt)

theorem Fits.caught (fit : Fits host ops) {catcher : V → Body χ} {cleanup : Body χ}
    {out : Receipt χ S} (tr : Segment l ops body w ⟨.stopped (.thrown v),t,es⟩)
    (ran : Segment l ops ((catcher v).onExit cleanup.cleanup) (l.put w t) out) :
    Segment l ops (body.protect (some catcher) cleanup) w
      ⟨out.outcome,out.state,es ++ out.events⟩ := by
  rw [fit.segment,l.read_put] at ran
  exact fit.segment.mpr (GeneratorControl.caught (fit.segment.mp tr) ran)

theorem Fits.return_skips_catch (fit : Fits host ops) {cleanup : Body χ} {out : Receipt χ S}
    (tr : Segment l ops body w ⟨.stopped (.returned v),t,es⟩)
    (ran : Segment l ops (cleanup.cleanup (.returned v)) (l.put w t) out)
    (handler : Option (V → Body χ)) :
    Segment l ops (body.protect handler cleanup) w
      ⟨out.outcome,out.state,es ++ out.events⟩ := by
  rw [fit.segment,l.read_put] at ran
  exact fit.segment.mpr (GeneratorControl.return_skips_catch (fit.segment.mp tr) ran)

end JsProof.Test262.GeneratorControlComposition
