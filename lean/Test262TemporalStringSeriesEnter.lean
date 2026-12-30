import Test262TemporalStringSeriesBindings

/-!
Resolve the original method before conversion. A member call performs
an inherited Get and a brand check on its receiver. Options are plain
data properties and the compare peer is copied in argument order.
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

theorem needs_peer (ok : q.permitted s as = true) (uses : s.op ≠ .create) :
    ∃ a, find q.peer as = some a := by
  simp only [Probe.permitted,Bool.and_eq_true,ite_eq_right uses] at ok
  have seen := ok.1.1
  cases eq : find q.peer as with
  | none => rw [eq] at seen; cases seen
  | some a => exact ⟨a,rfl⟩

def Receiver (r : Realm) (s : Signature) (as : List Anchor) (ids : Names)
    (m : Memory S) (q : Probe) (x : Text) : Prop :=
  s.site.op.proto = true →
    ∃ a, find q.peer as = some a ∧ Stored r s.zoned m a.point (ids q.peer) ∧
    (∀ call, Get call m.state.heap (ids q.peer) (key s.site.op.name) (.object (ids q.peer)) 2
      (.normal (.object r.fn),m.state.heap)) ∧
    TemporalInvalid.Enters s.site m.state (ids q.peer) [text x]

theorem receiver (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : q.permitted s as = true) :
    Receiver host.realm s as ids m q x := by
  intro proto
  have uses : s.op ≠ .create := by
    intro he
    unfold Signature.site at proto
    rw [he] at proto
    cases proto
  obtain ⟨a,hit⟩ := needs_peer ok uses
  have ready := env q.peer a hit
  exact ⟨a,hit,ready,ready.ready.method h.site proto,TemporalInvalid.enters ready.ready _⟩

/-- The non-string argument of compare is itself converted by copying
    the internal slots. If the string fails, a later copy never happens. -/
def Peer (r : Realm) (s : Signature) (as : List Anchor) (ids : Names)
    (q : Probe) (first : Bool) (m n : Memory S) :=
  if s.op = .compare ∧ q.later = first then
    ∃ a, find q.peer as = some a ∧ Copy r s.zoned m n a.point (ids q.peer)
  else m = n

theorem peer (first : Bool) (env : Present r s.zoned as ids m)
    (ok : q.permitted s as = true) : ∃ n, Peer r s as ids q first m n ∧ Ext m n := by
  by_cases atCall : s.op = .compare ∧ q.later = first
  · obtain ⟨a,hit⟩ := needs_peer ok (by rw [atCall.1]; decide)
    obtain ⟨n,copied,e⟩ := copy (env q.peer a hit)
    refine ⟨n,?_,e⟩
    rw [Peer,ite_eq_left atCall]
    exact ⟨_,hit,copied⟩
  · refine ⟨m,?_,Ext.refl _⟩
    rw [Peer,ite_eq_right atCall]

def Policy.value (pol : Policy) := text (ascii (if pol.ignored then "ignore" else "reject"))

def Policy.bag (pol : Policy) : Bag := .literal [(.offset,pol.value)]

def optionMemory (h : Host) (pol : Policy) (m : Memory S) : Memory S :=
  if pol.supplied then
    ⟨m.state.push (pol.bag.object h.realm h.fn) none,m.zones⟩
  else m

def Explicit (h : Host) (pol : Policy) (m n : Memory S) :=
  n = optionMemory h pol m ∧ (pol.supplied = true →
    let j := m.state.heap.nodes.length
    m.state.heap.node j = none ∧ n.state.heap.node j = some (pol.bag.object h.realm h.fn) ∧
    Seen n.state j pol.bag .disambiguation ∧ pol.bag.lookup .disambiguation = .undef ∧
    Seen n.state j pol.bag .offset ∧ pol.bag.lookup .offset = pol.value ∧
    Seen n.state j pol.bag .overflow ∧ pol.bag.lookup .overflow = .undef)

theorem explicit (h : Home host s m.state) (pol : Policy) :
    ∃ n, Explicit host pol m n ∧ Ext m n := by
  let obj := pol.bag.object host.realm host.fn
  obtain ⟨fresh,node,_,e⟩ := World.push_state m.state obj none
  refine ⟨optionMemory host pol m,⟨rfl,?_⟩,?_⟩
  · intro supplied
    rw [optionMemory,ite_eq_left supplied]
    have seen := TemporalPrecision.visible (b := pol.bag) (h.options.more e) node
    exact ⟨fresh,node,seen _,rfl,seen _,rfl,seen _,rfl⟩
  · unfold optionMemory
    split
    · exact Ext.plain m e
    · exact Ext.refl _

structure Started (strict : Bool) (host : Host) (s : Signature) (as : List Anchor)
    (ids : Names) (x : Text) (q : Probe) (m l : Memory S) : Prop where
  method : TemporalBuiltin.Resolved strict m.state.heap host.realm.root host.realm.fn s.site.target
  callable : host.realm.calls host.realm.fn = true
  self : Receiver host.realm s as ids m q x
  prepare : ∃ n, Explicit host q.policy m n ∧ Peer host.realm s as ids q true n l

theorem start (strict : Bool) (h : Home host s m.state)
    (env : Present host.realm s.zoned as ids m) (ok : q.permitted s as = true) :
    ∃ l, Started strict host s as ids x q m l ∧ Ext m l := by
  obtain ⟨n,opts,mn⟩ := explicit h q.policy
  obtain ⟨l,before,nl⟩ := peer true (env.more mn) ok
  exact ⟨l,⟨h.site.resolved strict,h.site.callable,receiver h env ok,n,opts,before⟩,mn.next nl⟩

end JsProof.Test262.TemporalStringSeries
