import Test262TemporalStringSeriesAnswer

/-!
Separate successful conversions from abrupt completion. The latter
allocates a fresh exception in the same realm. Only a successful
conversion can reach the second operand of compare.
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

inductive Completed (strict : Bool) (host : Host) (s : Signature) (as : List Anchor)
    (ids : Names) (q : Probe) (m : Memory S) : StringSeries.Result → Memory S → Prop
  | invalid {cause n} : q.expect = .range → Caught host.realm m.state n.state →
      n.zones = m.zones → Completed strict host s as ids q m (.invalid cause) n
  | returned {b i t u n} : Allocated host.realm s.zoned m b i t →
      Peer host.realm s as ids q false t u → Stored host.realm s.zoned u b i →
      Answer strict host s as q b i u n →
      Completed strict host s as ids q m (.valid b) n

def Invoked (strict : Bool) (host : Host) (s : Signature) (as : List Anchor)
    (ids : Names) (x : Text) (q : Probe) (m n : Memory S) :=
  ∃ l out, Started strict host s as ids x q m l ∧ Trial s as x q out ∧
    Completed strict host s as ids q l out n

theorem finish {out} (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : Trial s as x q out) :
    ∃ n, Completed strict host s as ids q m out n ∧ Ext m n := by
  have obs := ok.observation
  cases out with
  | invalid cause =>
    have ex : q.expect = .range := by
      simp only [matchesResult] at obs
      revert obs
      cases q.expect <;> intro obs <;> first | rfl | cases obs
    obtain ⟨t,caught,e⟩ := TemporalInvalid.caught h.site
    exact ⟨⟨t,m.zones⟩,.invalid ex caught rfl,Ext.plain m e⟩
  | valid b =>
    obtain ⟨v,expected⟩ := Bool.and_eq_true_iff.mp obs
    obtain ⟨i,t,made,mt⟩ := allocate host.realm s.zoned m (b := b) v
    obtain ⟨u,copied,tu⟩ := peer false (env.more mt) ok.arguments
    have mu := mt.next tu
    obtain ⟨n,checked,un⟩ := answer strict (h.more mu.heap) (made.slots.more tu) expected
    exact ⟨n,.returned made copied (made.slots.more tu) checked,mu.next un⟩

theorem invoke (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : permitted s as x q = true) :
    ∃ n, Invoked strict host s as ids x q m n ∧ Ext m n := by
  obtain ⟨out,test⟩ := trial ok
  obtain ⟨l,before,ml⟩ := start (x := x) strict h env test.arguments
  obtain ⟨n,after,ln⟩ := finish strict (h.more ml.heap) (env.more ml) test
  exact ⟨_,⟨l,out,before,test,after⟩,ml.next ln⟩

inductive Probed (strict : Bool) (host : Host) (s : Signature) (as : List Anchor)
    (ids : Names) (x : Text) : List Probe → Memory S → Memory S → Prop
  | nil {m : Memory S} : Probed strict host s as ids x [] m m
  | cons {q : Probe} {qs : List Probe} {m l n : Memory S} : Invoked strict host s as ids x q m l →
      Probed strict host s as ids x qs l n → Probed strict host s as ids x (q::qs) m n

theorem probes {qs : List Probe} (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : qs.all (permitted s as x) = true) :
    ∃ n, Probed strict host s as ids x qs m n ∧ Ext m n := by
  induction qs generalizing m with
  | nil => exact ⟨m,.nil,Ext.refl _⟩
  | cons q qs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨u,test,mu⟩ := invoke strict h env ok.1
    obtain ⟨n,remaining,un⟩ := ih (h.more mu.heap) (env.more mu) ok.2
    exact ⟨_,.cons test remaining,mu.next un⟩

end JsProof.Test262.TemporalStringSeries
