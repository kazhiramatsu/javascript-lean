import Test262TemporalStringSeriesAccess

/-!
Compute observable answers from the new value and the saved argument.
Numeric comparisons use an exactly representable result. The duration
constructor stores the same ten fields inspected by the helper.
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

/-- The default unit is a second for an Instant and an hour for a zoned
    value. Both measure elapsed time, even when the labels differ. -/
structure SpanRead (strict : Bool) (r : Realm) (s : Signature) (q : Probe) (a b : Point)
    (xs : List Literal) (m n : Memory S) : Prop where
  elapsed : (span s a b).normalized =
    (if s.op = .since then a.ns - b.ns else b.ns - a.ns)
  result : ∃ i, TemporalRound.Created r m.state ⟨.duration (span s a b),0⟩ i n.state ∧
    n.state.internal i = some (.duration (span s a b)) ∧
    Binding strict q (.object i) ∧ n.zones = m.zones
  fields : TemporalHelpers.Matches (.duration (span s a b)) .duration xs

theorem duration {xs} (strict : Bool) (r : Realm) (m : Memory S)
    (valid : (Payload.duration (span s b c)).valid = true)
    (ok : TemporalHelpers.check (.duration (span s b c)) .duration xs = true) :
    ∃ n, SpanRead strict r s q b c xs m n ∧ Ext m n := by
  obtain ⟨i,t,made,stored,e⟩ := TemporalRound.create
    (p := ⟨.duration (span s b c),0⟩) r m.state valid
  refine ⟨⟨t,m.zones⟩,⟨?_,⟨i,made,stored.slot,binding _ _ _,rfl⟩,
    TemporalHelpers.matches_check ok⟩,Ext.plain m e⟩
  rw [span,StringSeries.difference_value]
  simp only [decide_eq_true_eq]

def Answer (strict : Bool) (host : Host) (s : Signature) (as : List Anchor) (q : Probe)
    (b : Point) (i : ObjectId) (m n : Memory S) :=
  match s.op, q.expect, find q.peer as with
  | .create,.stamp ns zone,_ =>
    m = n ∧ Binding strict q (.object i) ∧ StampRead host s m b i ns zone
  | .compare,.sign k,some a =>
    m = n ∧ Binding strict q (Literal.integer k).value ∧
      signed q a.point b = k ∧ k.natAbs ≤ 1 ∧ (Literal.integer k).Exact
  | .equal,.truth v,some a =>
    m = n ∧ Binding strict q (.primitive (.flag v)) ∧
      equal s.zoned a.point b = v
  | .since,.span xs,some a | .until,.span xs,some a =>
    SpanRead strict host.realm s q a.point b xs m n
  | _,_,_ => False

theorem answer (strict : Bool) (h : Home host s m.state) (stored : Stored host.realm s.zoned m b i)
    (ok : agrees s as q b = true) :
    ∃ n, Answer strict host s as q b i m n ∧ Ext m n := by
  unfold agrees at ok
  unfold Answer
  revert ok
  cases s.op <;> cases q.expect <;> cases find q.peer as <;> intro ok <;>
    first | (cases ok; done) | skip
  · exact ⟨m,⟨rfl,binding _ _ _,readings h stored ok⟩,Ext.refl _⟩
  · exact ⟨m,⟨rfl,binding _ _ _,readings h stored ok⟩,Ext.refl _⟩
  · rename_i k a
    have hit : signed q a.point b = k ∧ k.natAbs ≤ 1 := of_decide_eq_true ok
    have exactInt : (Literal.integer k).safe = true :=
      decide_eq_true (Nat.le_trans hit.2 (by decide : 1 ≤ 2^53))
    exact ⟨m,⟨rfl,binding _ _ _,hit.1,hit.2,Literal.exact_value exactInt⟩,Ext.refl _⟩
  · exact ⟨m,⟨rfl,binding _ _ _,of_decide_eq_true ok⟩,Ext.refl _⟩
  · obtain ⟨valid,checked⟩ := Bool.and_eq_true_iff.mp ok
    exact duration strict host.realm m valid checked
  · obtain ⟨valid,checked⟩ := Bool.and_eq_true_iff.mp ok
    exact duration strict host.realm m valid checked

end JsProof.Test262.TemporalStringSeries
