import Test262TemporalZoneCall

/-!
Ordinary prototype membership for the UTC, numeric offset and annotated
time zone calls. The proof works with the allocated local time even when
its civil date differs from that of the UTC clock sample.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.TemporalZone
open Objects Objects.Temporal
open ZoneString (stamp Sample)

variable {S : Type} {r : Realm} {k : Now.Kind} {v : ZoneString.Zone} {x : Sample v k}
  {w t : World S} {i : ObjectId}

theorem Made.member (made : Made r k x w i t) :
    Lineage.contains t.heap i (r.proto k.family) = some true := by
  have node := made.2.2.2.1
  rw [(ZoneString.facts k x).1] at node
  have hit := made.1
  rw [World.create,ite_eq_left (ZoneString.facts k x).2] at hit
  cases hit
  rw [Lineage.contains,node]
  change Prototypes.walk _ _ (some (r.proto k.family)) (w.heap.nodes ++ [_]).length = _
  rw [List.length_append]
  exact ite_eq_left rfl

theorem Made.observed (made : Made r k x w i t) (s : Bool) (live : TemporalNow.Live r k w) :
    TemporalNow.Claim.Holds s r k t i false (.instanceOf k.family) := by
  have after := live.preserved made.2.2.2.2.2.2.2
  exact ⟨(after.read s).2.2,made.member,(Lineage.contains_iff made.member).mp rfl⟩

end JsProof.Test262.TemporalZone
