import FlowResizePacketCommand

/-! A command list can be split at any source boundary with the same
logical packet and physical image. Determinacy is stated for logical
packets, avoiding an extensionality requirement on byte functions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizePacket
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Packet pack unpackCells)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Linear (Code machine isolate isolate_iff)
open Flow (Runs)
open TypedResizeComposition (snapshot snapshot_iff)
open DataViewFlow (Trace)
variable {C : Type} {e : Element} {le : Bool} {u v w : Packet} {b d z : Block}
  {a : C} {xs ys : List C}
variable {L : Language C e le}

theorem trace (ok : Route L u b xs v d) :
    Trace (Flow.Series.compile (tick L) xs) u () v :=
  Flow.Linear.Paired.trace ok

theorem append :
    Route L u b (xs ++ ys) v d ↔ ∃ w z, Route L u b xs w z ∧ Route L w z ys v d :=
  Flow.Linear.Paired.append

theorem unique (left : Route L u b xs v d) (right : Route L u b xs w z) : v = w :=
  Flow.Linear.Paired.logical_unique left right

theorem finish (ok : Route L u b xs v d) :
    Image e le (unpackCells v) d :=
  snapshot_iff.mp (Flow.Linear.Paired.finish ok)

theorem route_iff (goal : Packet → Block → List C → Prop)
    (done : ∀ u b, Image e le (unpackCells u) b → goal u b [])
    (more : ∀ {u b a xs}, goal u b (a::xs) ↔
      ∃ v d, Step L u b a v d ∧ goal v d xs)
    (image : Image e le (unpackCells u) b) :
    (∃ v d, Route L u b xs v d) ↔ goal u b xs := by
  induction xs generalizing u b with
  | nil => exact ⟨fun _ => done u b image,fun _ => ⟨u,b,snapshot_iff.mpr image,rfl,rfl⟩⟩
  | cons a xs ih =>
    rw [more]
    constructor
    · rintro ⟨v,d,_,w,z,one,rest⟩
      have step : Step L u b a w z := one
      exact ⟨w,z,step,(ih (snapshot_iff.mp step.stored)).mp ⟨v,d,rest⟩⟩
    · rintro ⟨w,z,step,tail⟩
      obtain ⟨v,d,rest⟩ := (ih (snapshot_iff.mp step.stored)).mpr tail
      exact ⟨v,d,snapshot_iff.mpr image,w,z,step,rest⟩

end JsProof.Test262.ResizePacket
