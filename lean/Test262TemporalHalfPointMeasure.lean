import Test262TemporalHalfPointDefault

/-!
The total call uses the Duration just allocated by until. The object
literal writes unit first. The method reads relativeTo first.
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

def Reference.arg (j : ObjectId) : Reference → V
  | .receiver => .object j
  | .text s => .primitive (.text s)

def bag (u : Measure) (ref : Reference) (j : ObjectId) : Bag :=
  .literal [(.unit,.primitive (.text (plural u))),(.relativeTo,ref.arg j)]

def TotalReads (w : World S) (id : ObjectId) (u : Measure) (ref : Reference) (i : ObjectId) :=
  let b := bag u ref i
  Options.readOrder .total .duration = some [.get .relativeTo,.get .unit,.validate .unit .all] ∧
  TemporalPrecision.Seen w id b .relativeTo ∧ b.lookup .relativeTo = ref.arg i ∧
  TemporalPrecision.Seen w id b .unit ∧ b.lookup .unit = .primitive (.text (plural u)) ∧
  settings u = true

structure MeasureCall (strict : Bool) (r : Realm) (fn : ObjectId) (u : Measure) (q : Nat)
    (ref : Reference) (a b : Point) (i : ObjectId) (d : Duration) (k : ObjectId)
    (w z : World S) : Prop where
  resolved : Resolved strict w.heap r.root r.fn totalSite.target
  lookup : TemporalInvalid.MemberLookup r totalSite w k
  callable : r.calls r.fn = true
  invoke : ∃ id, w.heap.node id = none ∧ id = w.heap.nodes.length ∧
    z = w.push ((bag u ref i).object r fn) none ∧
    TemporalInvalid.Enters totalSite z k [.object id] ∧ z.internal k = some (.duration d) ∧
    TotalReads z id u ref i ∧ z.internal i = some a.payload ∧ Total u q a b ref d

theorem measure (strict : Bool) (home : Home h f fn g w) (held : Held h.base w a i)
    (result : Held h.base w ⟨.duration d,0⟩ k) (good : Total u q a b ref d) :
    ∃ z, MeasureCall strict (durationRealm h g) fn u q ref a b i d k w z ∧
      w.extendsHeap z := by
  let r := durationRealm h g
  have receiver : Held r w ⟨.duration d,0⟩ k := ⟨result.ready,result.slot⟩
  have clean : Pristine r fn w := ⟨home.clean.root,home.clean.function⟩
  have found := TemporalInvalid.Ready.method receiver.ready home.total rfl
  obtain ⟨fresh,node,_,wz⟩ := World.push_state w ((bag u ref i).object r fn) none
  have entry := receiver.more wz
  have enter := TemporalInvalid.enters (s := totalSite) entry.ready [.object w.heap.nodes.length]
  have get := TemporalPrecision.visible (clean.more wz) node
  exact ⟨_,⟨home.total.resolved strict,found,home.total.callable,_,fresh,rfl,rfl,enter,
    entry.slot,⟨rfl,get .relativeTo,rfl,get .unit,rfl,good.options⟩,
    (held.more wz).slot,good⟩,wz⟩

end JsProof.Test262.TemporalHalfPoint
