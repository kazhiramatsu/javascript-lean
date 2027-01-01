import FlowTemporalZoneState

/-!
The original profile hides the label map after each individual
operation. Keep it in the trace, project only after composition, and
preserve every old object's label alongside its slots and descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneComposition
open Objects Objects.Temporal
open Values (Text Number)
open TemporalZone (Expected Form Action Zones)
open Objects.Temporal.ZoneString (Zone Verdict label)
open GeneratorMeta (V key ascii num)
open TemporalInvalid (text)
open Flow (Runs)
variable {S A B : Type} {w t u h : World S} {i j k n m : Nat}
  {zs zt zu : Zones} {r : TemporalInvalid.Realm} {strict : Bool} {global : Object}
  {x y : Text} {xs ys : List Text} {z : Zone}


structure Preserved (w : World S) (zs : Zones) (t : World S) (zt : Zones) : Prop where
  heap : w.extendsHeap t
  labels : ∀ i o, w.heap.node i = some o → zt i = zs i

theorem unchanged (w : World S) (zs : Zones) : Preserved w zs w zs :=
  ⟨World.unchanged _,fun _ _ _ => rfl⟩

theorem unchangedLabels (ext : w.extendsHeap t) (zs : Zones) : Preserved w zs t zs :=
  ⟨ext,fun _ _ _ => rfl⟩

theorem chain (first : Preserved w zs u zu) (next : Preserved u zu t zt) :
    Preserved w zs t zt :=
  ⟨World.append first.heap next.heap,fun i o node =>
    (next.labels i o (first.heap.2 i o node).1).trans (first.labels i o node)⟩

structure Models (plan : Plan S) (op : World S → World S → Prop) : Prop where
  sound : ∀ {w zs t zt}, Trace plan w zs () t zt → op w t ∧ Preserved w zs t zt
  complete : ∀ {w zs t}, op w t → Executes plan w zs t

variable {c : Plan S} {op : World S → World S → Prop}

theorem models_iff (ok : Models c op) : Executes c w zs t ↔ op w t :=
  ⟨fun ⟨_,ran⟩ => (ok.sound ran).1,ok.complete⟩

theorem unique (ok : Models c op) (left : op w t) (right : op w u) : t = u := by
  obtain ⟨_,one⟩ := ok.complete (zs:=fun _ => none) left
  obtain ⟨_,two⟩ := ok.complete (zs:=fun _ => none) right
  exact (fixed one two).1

theorem done_iff : Trace (.done ()) w zs () t zt ↔ w = t ∧ zs = zt := by
  rw [Trace,Flow.Counter.trace_iff,Runs.done_iff,and_iff_right rfl]
  exact ⟨Prod.mk.inj,fun ⟨eq,f⟩ => by cases eq;cases f;rfl⟩

theorem lifted_step {s : TemporalWorld.Code S Unit} {rest : Code S A}
    {ok : World S → Prop} {value : A}
    (read : ∀ {w t}, Runs TemporalWorld.system s w () t ↔ ok w ∧ w = t) :
    Trace (seq (lift s) rest) w zs value t zt ↔ ok w ∧ Trace rest w zs value t zt := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,_,one,next⟩
    obtain ⟨ran,rfl⟩ := lift_iff.mp one
    obtain ⟨yes,rfl⟩ := read.mp ran
    exact ⟨yes,next⟩
  · rintro ⟨yes,next⟩
    exact ⟨_,_,lift_iff.mpr ⟨read.mpr ⟨yes,rfl⟩,rfl⟩,next⟩

end JsProof.Test262.TemporalZoneComposition
