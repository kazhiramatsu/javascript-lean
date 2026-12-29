import Test262TemporalFractionSite

/-!
Each callback builds a new one-property bag. Ordered conversion
fetches the missing prefix and then the present data property. The
failing numeric conversion does not consult a subsequent field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFraction
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)

open TemporalInfinity (Fetch Holds entry fetch)

structure Attempt (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) (k : Part)
    (neg : Bool) (w t : World S) : Prop where
  resolves : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  member : p.site.op.proto = true → TemporalInvalid.MemberLookup r p.site w i
  exact : NumberOps.Ratio (.number (number neg)) (if neg then -15 else 15) 10
  called : ∃ j u, w.heap.node j = none ∧ j = w.heap.nodes.length ∧
    u = w.push (entry r [] k (value neg)) none ∧ Holds r u j [] k (value neg) ∧
    (p.site.op.proto = true → TemporalInvalid.Enters p.site u i [.object j]) ∧
    Fetch u j [] k (value neg) durationKeys ∧
    (∀ rest, gate r u (number neg) rest = TemporalInvalid.raiseRange r u) ∧
    TemporalInvalid.Caught r u t

variable {S : Type} {w t u : World S} {r : Realm} {s : Site} {p : Program}
  {i j : ObjectId} {k : Part} {v : V} {neg : Bool} {strict : Bool}

theorem attempt (strict : Bool) (neg : Bool)
    (ok : Checked p) (h : Context r p i w) (key : k ∈ p.keys) :
    ∃ t, Attempt strict r p i k neg w t ∧ w.extendsHeap t := by
  obtain ⟨fresh,node,slot,ext⟩ := World.push_state w (entry r [] k (value neg)) none
  have holds : Holds r _ _ [] k (value neg) := ⟨node,slot⟩
  have cur := h.preserved ext
  obtain ⟨t,caught,out⟩ := TemporalInvalid.caught cur.live
  exact ⟨t,⟨h.live.resolved strict,h.live.callable,
      fun yes => (h.ready yes).method h.live yes,exact neg,
      _,_,fresh,rfl,rfl,holds,(fun yes => TemporalInvalid.enters (cur.ready yes) _),
      fetch holds cur.clean (ok.all _ key),fail_before_next _ _ _,caught⟩,World.append ext out⟩

end JsProof.Test262.TemporalFraction
