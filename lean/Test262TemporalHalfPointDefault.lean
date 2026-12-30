import Test262TemporalHalfPointRealm

/-!
The unrounded call takes just one argument. Its omitted options produce
a fresh default object after the conversion of that argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalHalfPoint
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Options (Measure Step Field)
open Objects.Temporal.Rounding (Civil Mode)
open TemporalRound (Point Held Created)
open TemporalInvalid (Live Realm Site)
open TemporalPrecision (Pristine Bag Bound get Env)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open TemporalSpanSeries (Source)
open GeneratorMeta (V key ascii unpack guarded)
variable {S : Type} {w t v z : World S} {i j k l fn g : ObjectId} {r : Realm}
  {a b : Point} {q : Nat} {u : Measure} {d : Duration} {strict since : Bool}
open TemporalShiftSeries (Host Api)
variable {h : Host} {f : Family} {x : Trial} {ref : Reference}

def domain (f : Family) :=
  decide (f = .date ∨ f = .dateTime ∨ f = .yearMonth ∨ f = .zonedDateTime)

def fine (f : Family) : Measure :=
  match f with
  | .date => .day
  | .yearMonth => .month
  | _ => .nanosecond

theorem omitted {largest} (ok : domain f = true) (usual : SpanSeries.usual f = some largest) :
    TemporalSpanSeries.read .absent f = some ⟨largest,fine f,1,.trunc⟩ := by
  rcases of_decide_eq_true ok with rfl | rfl | rfl | rfl <;> cases usual <;> rfl

structure DefaultCall (strict : Bool) (r : Realm) (fn : ObjectId) (a b : Point)
    (i j : ObjectId) (w z : World S) (d : Duration) (k : ObjectId) : Prop where
  resolved : Resolved strict w.heap r.root r.fn (site a.payload.family false).target
  lookup : TemporalInvalid.MemberLookup r (site a.payload.family false) w i
  callable : r.calls r.fn = true
  invoke : ∃ id t y v largest,
    TemporalPrecision.Setup r fn .absent w b id t y v ∧
    TemporalInvalid.Enters (site a.payload.family false) t i [.object j] ∧
    t.internal i = some a.payload ∧ t.internal j = some b.payload ∧
    TemporalSpanSeries.ReadOptions v id .absent a.payload.family
      ⟨largest,fine a.payload.family,1,.trunc⟩ ∧
    Exact.Result false largest a.payload b.payload d ∧
    Created r v ⟨.duration d,0⟩ k z ∧ Held r z ⟨.duration d,0⟩ k

theorem unrounded (strict : Bool) (dom : domain a.payload.family = true)
    (home : Home h a.payload.family fn g w) (pair : TemporalDelta.Pair h.base w a b i j)
    (good : Total u q a b ref d) :
    ∃ z k, DefaultCall strict h.base fn a b i j w z d k ∧ Held h.base z ⟨.duration d,0⟩ k ∧
      w.extendsHeap z := by
  have live : Live h.base (site a.payload.family false) w := home.method false
  have found := TemporalInvalid.Ready.method pair.left.ready live rfl
  have valid : b.payload.valid = true := by
    obtain ⟨_,stored,_,valid,_⟩ := pair.right.ready
    cases Option.some.inj (stored.symm.trans pair.right.slot)
    exact valid
  obtain ⟨id,t,y,v,setup⟩ := TemporalPrecision.prepare h.base fn .absent w valid
  have entry := pair.more setup.before
  have enter := TemporalInvalid.enters (s := site a.payload.family false) entry.left.ready [.object j]
  obtain ⟨largest,normal,calculated⟩ := good.computed
  have wv := World.append setup.before setup.after
  have reads := TemporalSpanSeries.read_options (home.clean.more wv) setup.options (omitted dom normal)
  obtain ⟨k,z,made,held,vz⟩ :=
    TemporalRound.create h.base v (p := ⟨.duration d,0⟩) good.valid
  exact ⟨z,k,⟨live.resolved strict,found,live.callable,id,t,y,v,largest,setup,enter,
    entry.left.slot,entry.right.slot,reads,calculated,made,held⟩,held,World.append wv vz⟩

end JsProof.Test262.TemporalHalfPoint
