import Test262TemporalStringSeriesEnter
import Test262TemporalDurationStringObserve

/-!
Observation of a fresh time reads the branded internal coordinate.
Zone access goes through the actual result receiver and the separately
maintained zone table.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalZoneBag (Kind)
open TemporalInvalid (Realm Site Live)
open Objects.Temporal.StringSeries (Point family equal difference Parsed)
open ZoneString (Zone label)
variable {S : Type} {s : Signature} {z : Bool} {r : Realm}
  {p : Program} {a : Anchor} {q : Probe} {as : List Anchor} {x : Text} {b c : Point}
  {i j k : ObjectId} {strict : Bool} {host : Host}
open TemporalZone (Zones store)
open TemporalRound (Held Created)
open TemporalInvalid (Ready Caught)
open TemporalTransfer (Bound bound)
variable {m n l : Memory S}
variable {ids : Names}
open TemporalInvalid (text)
open TemporalPrecision (Bag Seen)
open Objects.Temporal.Options (Field)

theorem epoch (h : Home host s m.state) (p : Stored host.realm s.zoned m b i) :
    TemporalDurationString.Epoch m.state s.site.family i b.ns := by
  obtain ⟨_,_,_,_,node⟩ := p.ready
  obtain ⟨_,holder,own⟩ := h.epoch
  refine ⟨?_,⟨host.epoch,?_⟩,?_⟩
  · change TemporalGetter.registered _ (TemporalAPI.getters (family s.zoned).name) = true
    cases s.zoned <;> decide
  · intro call eq
    refine ⟨_,Search.parent node rfl rfl (.own holder own),?_⟩
    rw [← eq]
    exact Objects.Read.getter
  · change enter m.state.slots (.require (family s.zoned)) _ _ _ _ = _
    rw [accepted p.ready.branded,TemporalDurationString.getter,p.held.slot]
    cases s.zoned <;> rfl

def ZoneAccess (host : Host) (m : Memory S) (b : Point) (i : ObjectId) :=
  (∀ call : Calls S, call host.zone (.object i) [] m.state.heap =
    (.normal (text (label b.zone)),m.state.heap) →
    Get call m.state.heap i (key "timeZoneId") (.object i) 2
      (.normal (text (label b.zone)),m.state.heap)) ∧
  enter m.state.slots (.require .zonedDateTime) (.object i) [] m.state.heap
    (fun j _ heap => (TemporalZone.field m.zones m.state j).map (fun result => (.normal result,heap))) =
      some (.normal (text (label b.zone)),m.state.heap)

theorem access (h : Home host s m.state) (zoned : s.zoned = true)
    (p : Stored host.realm s.zoned m b i) : ZoneAccess host m b i := by
  obtain ⟨_,parent,own⟩ := h.zone zoned
  obtain ⟨_,_,_,_,node⟩ := p.ready
  constructor
  · intro call eq
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← eq]
    exact Objects.Read.getter
  · rw [zoned] at p
    have branded : m.state.slots i .zonedDateTime = true := p.ready.branded
    have present : m.zones i = some b.zone := p.zone
    rw [accepted branded]
    change Option.map _ (TemporalZone.field _ m.state i) = _
    rw [TemporalZone.field,p.held.slot]
    change (Option.map _ (do pure (text (label (← m.zones i))))) = _
    rw [present]
    rfl

def Binding (strict : Bool) (q : Probe) (v : V) : Prop :=
  ∀ name, q.bind = some name → Bound strict name v

theorem binding (strict : Bool) (q : Probe) (v : V) : Binding strict q v :=
  fun name _ => bound strict name v

structure StampRead (host : Host) (s : Signature) (m : Memory S) (b : Point)
    (i : ObjectId) (ns : Option Int) (zone : Option Text) : Prop where
  observed : ns.isSome = true ∨ zone.isSome = true
  epochValue : ∀ k, ns = some k → k = b.ns ∧ TemporalDurationString.Epoch m.state s.site.family i k
  zoneValue : ∀ k, zone = some k → k = label b.zone ∧ s.zoned = true ∧ ZoneAccess host m b i

theorem readings {ns zone} (h : Home host s m.state)
    (p : Stored host.realm s.zoned m b i) (ok : stampOK s b ns zone = true) :
    StampRead host s m b i ns zone := by
  rw [stampOK,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true] at ok
  refine ⟨ok.1.1,?_,?_⟩
  · intro k hit
    subst ns
    have eq : k = b.ns := of_decide_eq_true ok.1.2
    exact ⟨eq,eq.symm ▸ epoch h p⟩
  · intro k hit
    subst zone
    have both : (s.zoned && decide (k = label b.zone)) = true := ok.2
    rw [Bool.and_eq_true] at both
    exact ⟨of_decide_eq_true both.2,both.1,access h both.1 p⟩

end JsProof.Test262.TemporalStringSeries
