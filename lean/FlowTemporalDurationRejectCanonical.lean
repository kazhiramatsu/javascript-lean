import FlowTemporalDurationRejectRun

/-!
A deterministic evaluator returns the original execution's unique
post-state. Uniqueness also holds for arbitrary relational witnesses
without requiring an admissible site or a pristine entry world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRejectComposition
open Objects Objects.Temporal TemporalDurationReject
open Values (Text Number)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean Global Fault TypeErrorInfo)
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z m : World S} {r : Realm} {e : TypeErrorInfo}
  {i j fn : ObjectId} {strict : Bool} {f : Fault} {c : TemporalDurationReject.Call}
  {xs ys : Fields} {ks : List Part} {k : Part} {x : V} {v : Option Scalar} {d : Duration}
  {a : Shape} {arg : Argument} {opt : Option Text} {p : TemporalDurationReject.Program}

open TemporalInvalidComposition (construct_iff)
open TemporalWorld (Trace trace_iff)

def canonical (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : TemporalDurationReject.Program) (w : World S) :=
  TemporalPlans.evaluate (compile strict r e fn p) w

theorem canonical_trace : canonical strict r e fn p w = some ((),t) ↔
    Trace (compile strict r e fn p) w () t :=
  TemporalPlans.computed.symm

theorem end_replay (h : Ended strict r e fn p w t) :
    canonical strict r e fn p w = some ((),t) := by
  obtain ⟨_,_,made,_,run,_⟩ := h
  exact canonical_trace.mpr (trace_iff.mpr
    (Runs.bind (construct_iff.mpr made) (body_iff.mpr run)))

theorem canonical_result (admitted : Admitted p.call) (global : Global r e p.call.site w)
    (clean : Pristine r fn w) :
    canonical strict r e fn p w = some ((),t) ↔ Ended strict r e fn p w t :=
  canonical_trace.trans (trace_ended admitted global clean)

theorem unique_result (first : Ended strict r e fn p w t) (second : Ended strict r e fn p w z) :
    t = z :=
  congrArg Prod.snd (Option.some.inj ((end_replay first).symm.trans (end_replay second)))

theorem total (strict : Bool) (legal : Admitted p.call) (tests : good p.call p.body = true)
    (live : Global r e p.call.site w) (clean : Pristine r fn w) :
    ∃ t, canonical strict r e fn p w = some ((),t) ∧ w.extendsHeap t := by
  obtain ⟨_,_,made,ctx,ext⟩ := setup legal live clean
  obtain ⟨_,executed,frame⟩ := run strict ctx tests
  exact ⟨_,canonical_trace.mpr (trace_iff.mpr
    (Runs.bind (construct_iff.mpr made) (body_iff.mpr executed))),World.append ext frame⟩

end JsProof.Test262.TemporalDurationRejectComposition
