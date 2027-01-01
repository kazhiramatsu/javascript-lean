import FlowTemporalDurationRejectGather

/-!
The direct script uses statement order. In the overflow loop the same
assertion is applied with a newly allocated options object per element.
An array of shapes instead allocates all objects before its first call.
These equivalences apply to arbitrary worlds and assertion lists.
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

open TemporalTables (each each_iff sequence_iff)
variable {q : Assertion} {task : Body} {first rest : List Assertion}

def mode (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (c : TemporalDurationReject.Call) (i : ObjectId) (q : Assertion) (mode : Text) : Code S Unit :=
  direct strict r e fn c i (some mode) q

theorem mode_iff : TemporalTables.Implements (S := S) (mode strict r e fn c i q)
    (tryMode strict r e fn c i q) := direct_iff

def body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (fn : ObjectId)
    (c : TemporalDurationReject.Call) (i : ObjectId) : Body → Code S Unit
  | .series qs => Flow.Series.compile (direct strict r e fn c i none) qs
  | .objects shapes f => objects strict r e fn c i shapes f
  | .overflow modes q => each r stringValue (mode strict r e fn c i q) modes

theorem body_iff : Runs sys (body strict r e fn c i task) w () t ↔
    Run strict r e fn c i w task t := by
  cases task with
  | series => exact sequence_iff direct_iff
  | objects => exact objects_iff
  | overflow => exact each_iff mode_iff

theorem body_frame (run : Run strict r e fn c i w task t) : w.extendsHeap t := by
  cases task with
  | series =>
    exact TemporalTables.preserves_series (act := Direct strict r e fn c i none)
      (fun step => (direct_frame step).1) run
  | objects =>
    obtain ⟨_,_,made,calls⟩ := run
    exact (objects_final made calls).1
  | overflow modes q =>
    exact TemporalTables.each_preserves (act := tryMode strict r e fn c i q)
      (fun step => (direct_frame step).1) run

theorem append :
    TemporalWorld.Trace (body strict r e fn c i (.series (first ++ rest))) w () t ↔
    ∃ u, TemporalWorld.Trace (body strict r e fn c i (.series first)) w () u ∧
      TemporalWorld.Trace (body strict r e fn c i (.series rest)) u () t :=
  Flow.Series.trace_append

end JsProof.Test262.TemporalDurationRejectComposition
