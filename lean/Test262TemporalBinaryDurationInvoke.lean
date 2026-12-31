import Test262TemporalBinaryDurationRealm

/-!
Resolve the script's actual references. The comparison reads the same argument twice, allocates two duration instances, creates default options and takes the slot equality branch.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {r : Realm} {i j k fn : ObjectId}
  {a : Bag} {d b : Duration} {x y : V} {strict sub : Bool} {s : Text} {m : Method}

open TemporalInvalid (MemberLookup Enters)
open TemporalDurationOrder (Arguments Defaults args)

structure Invoke (strict : Bool) (r : Realm) (m : Method) (i j : ObjectId) (w : World S) : Prop where
  listed : m.site.target.Listed
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn m.site.target
  callable : r.calls r.fn = true
  receiver : ∀ p, m.receiver = some p → Held r w p i ∧ MemberLookup r m.site w i ∧
    Enters m.site w i [.object j]

theorem invoke (strict : Bool) (j : ObjectId) (h : Active r fn i m w) :
    Invoke strict r m i j w := by
  refine ⟨TemporalBuiltin.listed ?_,h.live.resolved strict,h.live.callable,?_⟩
  · cases m with
    | compare | fromBag => decide
    | arithmetic sub | clock sub => cases sub <;> decide
  · intro p eq
    have held := h.held p eq
    have facts : p.payload.family = m.site.family ∧ m.site.op.proto = true := by
      cases m with
      | compare | fromBag => cases eq
      | arithmetic sub | clock sub => cases eq; cases sub <;> exact ⟨rfl,rfl⟩
    have ready := held.ready
    rw [facts.1] at ready
    exact ⟨held,ready.method h.live facts.2,TemporalInvalid.enters ready _⟩

structure Print (strict : Bool) (r : Realm) (w : World S) (j : ObjectId) (d : Duration)
    (s : Text) : Prop where
  slot : Held r w (point d) j
  member : ∃ k, k ≠ r.fn ∧ r.calls k = true ∧
    TemporalBuiltin.Resolved strict w.heap r.root k (TemporalInvalid.Site.mk .duration .stringify).target ∧
    MemberLookup (printer r k) ⟨.duration,.stringify⟩ w j
  entered : Enters ⟨.duration,.stringify⟩ w j []
  same : Displays d s

theorem printResult (strict : Bool) (fmt : Formatter r w) (held : Held r w (point d) j)
    (txt : Displays d s) : Print strict r w j d s := by
  obtain ⟨k,diff,live⟩ := fmt
  have ready : TemporalInvalid.Ready (printer r k) w Family.duration j := held.ready
  exact ⟨held,⟨k,diff,live.callable,live.resolved strict,ready.method live rfl⟩,
    TemporalInvalid.enters held.ready _,txt⟩

structure Convert (r : Realm) (w : World S) (j : ObjectId) (a : Bag) (d : Duration)
    (k : ObjectId) (u : World S) : Prop where
  read : Reads w j a d
  create : Created r w (point d) k u
  held : Held r u (point d) k

theorem convertArg (h : Global r fn m w) (obj : Prepared r fn w (input a) (.object j))
    (good : Converted a d) : ∃ k u, Convert r w j a d k u ∧ w.extendsHeap u := by
  obtain ⟨_,eq,read⟩ := reads h.clean obj good
  cases eq
  obtain ⟨k,u,made,held,ext⟩ := TemporalRound.create r w (p := point d) good.slots.output
  exact ⟨k,u,⟨read,made,held⟩,ext⟩

def Compare (r : Realm) (w : World S) (j : ObjectId) (a : Bag) (d : Duration) (z : World S) :=
  Arguments j j false (args j j false) ∧ ∃ k l u v, Convert r w j a d k u ∧
    Convert r u j a d l v ∧ Defaults v false z ∧ DurationOrder.Computes d d (.number 0) ∧
    Number.ofInt (0 : Int) = Number.ofNat 0

theorem compareSame (h : Global r fn m w) (obj : Prepared r fn w (input a) (.object j))
    (good : Converted a d) : ∃ z, Compare r w j a d z ∧ w.extendsHeap z := by
  obtain ⟨k,u,first,wu⟩ := convertArg h obj good
  obtain ⟨l,v,second,uv⟩ := convertArg (h.more wu) (obj.later wu) good
  obtain ⟨z,defaults,vz⟩ := TemporalDurationOrder.defaults v false
  exact ⟨z,⟨TemporalDurationOrder.supplied j j false,k,l,u,v,first,second,defaults,
    .identical rfl,rfl⟩,World.append wu (World.append uv vz)⟩

end JsProof.Test262.TemporalBinaryDuration
