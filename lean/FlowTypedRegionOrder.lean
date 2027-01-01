import FlowTypedRegionConversions

/-!
Noninterference uses only the conversions that actually ran.
An arbitrary blocked or destructive count plan is immaterial on
the first two paths. A completed second conversion can invalidate a
previously live buffer before the capacity observation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRegionComposition
open Objects TypedArrays Region Flow.Linear
open DataViewFlow (Trace)
open DataViews (Error)
variable {S : Type} {p : Input S} {s t u : S} {i : ObjectId} {start n : Nat}
  {count : Option Nat} {w : Witness} {out : Except Fault Witness}


variable {off arg : Index S} {other : Option (Index S)} {cause : Error}

theorem offset_throws (first : Trace off s (.error cause) t) :
    Trace (construct p i ⟨off,other⟩) s (.error (.offset cause)) t := by
  rw [Trace,trace_iff,construct,Flow.Linear.sequence,trace_iff.mp first]
  rfl

theorem unaligned (first : Trace off s (.ok start) t) (bad : start % p.element.bytes ≠ 0) :
    Trace (construct p i ⟨off,other⟩) s (.error .misaligned) t := by
  rw [Trace,trace_iff,construct,Flow.Linear.sequence,trace_iff.mp first]
  change effect (aligned p i start other) t = _
  rw [aligned,ite_eq_left bad]
  rfl

theorem count_throws (first : Trace off s (.ok start) t) (good : start % p.element.bytes = 0)
    (second : Trace arg t (.error cause) u) :
    Trace (construct p i ⟨off,some arg⟩) s (.error (.length cause)) u := by
  rw [Trace,trace_iff,construct,Flow.Linear.sequence,trace_iff.mp first]
  change effect (aligned p i start (some arg)) t = _
  rw [aligned,ite_eq_right (not_not_intro good),length,Flow.Linear.sequence,trace_iff.mp second]
  rfl

theorem detached (first : Trace off s (.ok start) t) (good : start % p.element.bytes = 0)
    (second : Trace arg t (.ok n) u) (gone : p.observe u = .detached) :
    Trace (construct p i ⟨off,some arg⟩) s (.error .detached) u := by
  rw [Trace,trace_iff,construct,Flow.Linear.sequence,trace_iff.mp first]
  change effect (aligned p i start (some arg)) t = _
  rw [aligned,ite_eq_right (not_not_intro good),length,Flow.Linear.sequence,trace_iff.mp second]
  exact trace_iff.mp (observe_iff.mpr (.detached gone))

end JsProof.Test262.TypedRegionComposition
