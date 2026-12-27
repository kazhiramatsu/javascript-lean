import ObjectPrimitiveTransition
import ObjectStringBuildPlan

/-! Lift a transitive frame through conversion requests, complete
String plans and length-bounded string construction. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings

structure Tracks (ops : Ops S) (R : Heap S → Heap S → Prop) : Prop extends
    Conversion.Tracks ops.conversion R where
  regexp : ∀ {h v out}, ops.isRegExp h v = some out → R h out.2

variable {S A : Type} {ops : Ops S} {R : Heap S → Heap S → Prop}
    {h t : Heap S} {out : Outcome S A} {request : Request A}

theorem Tracks.coerced (steps : Tracks ops R) (proof : Coerced ops h x hint f out) :
    R h out.2 := by
  cases proof with
  | typeError conversion | thrown conversion | value conversion _ =>
    have kept := steps.toTracks.conversion conversion
    exact kept

theorem Tracks.evaluated (steps : Tracks ops R)
    (proof : request.Evaluated ops h out) : R h out.2 := by
  cases request with
  | text | number => exact steps.coerced proof
  | regexp => exact steps.regexp proof

theorem Tracks.history (steps : Tracks ops R)
    (proof : Effects ops h events result t) : R h t := by
  induction proof with
  | done => exact steps.same _
  | failed req | thrown req => exact steps.evaluated req
  | next req _ rest => exact steps.compose (steps.evaluated req) rest

theorem Tracks.execution (steps : Tracks ops R)
    (proof : Executes ops h p tr) : R h tr.heap := steps.history (effects proof)

theorem Tracks.build (steps : Tracks ops R)
    (proof : Build.Execution ops h p report) : R h report.heap := by
  induction proof with
  | done | typeError | rangeError => exact steps.same _
  | failed req | thrown req => exact steps.evaluated req
  | next req _ rest => exact steps.compose (steps.evaluated req) rest

end JsProof.Objects.Strings
