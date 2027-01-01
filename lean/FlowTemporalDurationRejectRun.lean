import FlowTemporalDurationRejectBody
import FlowTemporalEvaluateCore

/-!
Bind the freshly constructed receiver to the body. The receiver context
and the final frame are derived. No test of either predicate is emitted.
The original execution quantifies away the final state. Expose that state
here for composition, then prove the exact existential projection.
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

open TemporalInvalidComposition (construct construct_iff construction_preserves)
open TemporalWorld (Trace trace_iff system)

def compile (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : TemporalDurationReject.Program) : Code S Unit :=
  (construct r p.call.input).bind fun i => body strict r e fn p.call i p.body

def Ended (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (p : TemporalDurationReject.Program) (w t : World S) :=
  ∃ i u, TemporalInvalid.New r w p.call.input i u ∧ Context r e fn p.call i u ∧
    Run strict r e fn p.call i u p.body t ∧ w.extendsHeap t

theorem recover_context (admitted : Admitted c) (global : Global r e c.site w)
    (clean : Pristine r fn w) (made : TemporalInvalid.New r w c.input i u) :
    Context r e fn c i u := by
  obtain ⟨_,_,created,ctx,_⟩ := TemporalDurationReject.setup admitted global clean
  obtain ⟨rfl,rfl⟩ := TemporalWorld.deterministic (sys := system)
    (construct_iff.mpr made) (construct_iff.mpr created)
  exact ctx

theorem run_iff (admitted : Admitted p.call) (global : Global r e p.call.site w)
    (clean : Pristine r fn w) :
    Runs sys (compile strict r e fn p) w () t ↔ Ended strict r e fn p w t := by
  rw [compile,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,started,after⟩
    have made := construct_iff.mp started
    have done := body_iff.mp after
    exact ⟨_,_,made,recover_context admitted global clean made,done,
      World.append (construction_preserves made) (body_frame done)⟩
  · rintro ⟨_,_,made,_,done,_⟩
    exact ⟨_,_,construct_iff.mpr made,body_iff.mpr done⟩

theorem trace_ended (admitted : Admitted p.call) (global : Global r e p.call.site w)
    (clean : Pristine r fn w) :
    Trace (compile strict r e fn p) w () t ↔ Ended strict r e fn p w t :=
  trace_iff.trans (run_iff admitted global clean)

theorem execution_iff (admitted : Admitted p.call) (global : Global r e p.call.site w)
    (clean : Pristine r fn w) :
    (∃ t, Trace (compile strict r e fn p) w () t) ↔ Executed strict r e fn w p := by
  constructor
  · rintro ⟨_,trace⟩
    obtain ⟨_,_,made,ctx,run,ext⟩ := (trace_ended admitted global clean).mp trace
    exact ⟨_,_,_,made,ctx,run,ext⟩
  · rintro ⟨_,_,_,made,ctx,run,ext⟩
    exact ⟨_,(trace_ended admitted global clean).mpr ⟨_,_,made,ctx,run,ext⟩⟩

theorem then_iff {A : Type} {after : Code S A} {x : A} (admitted : Admitted p.call)
    (global : Global r e p.call.site w) (clean : Pristine r fn w) :
    Trace (seq (compile strict r e fn p) after) w x t ↔
      ∃ u, Ended strict r e fn p w u ∧ Trace after u x t := by
  rw [trace_iff,seq_iff]
  exact exists_congr fun _ => and_congr (run_iff admitted global clean) trace_iff.symm

end JsProof.Test262.TemporalDurationRejectComposition
