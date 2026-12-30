import Test262TemporalZoneBagOutcome

/-!
Resolve the call site, allocate the bag and check the receiver before
performing either conversion. A reversed comparison converts the peer
first. The successful or exceptional completion preserves the peer.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneBag
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Bag Atom Stored Access Clean)
open TemporalInvalid (Realm Site Live text)
open ZoneString (Zone label)
open ISO.Bounds (zoneNS)
open TemporalZone (Expected Form Zones)
open TemporalTransfer (Bound)
open TemporalTransfer (Endpoints Output record)

variable {S : Type} {w u t : World S} {r : Realm} {s : Bool} {k : Kind}
  {x : Text} {z : Zone} {d : Civil} {i j : ObjectId} {a : Item} {b : Option Point}

def Method (r : Realm) (k : Kind) (i : ObjectId) (w : World S) :=
  k.op.proto = true → ∀ call,
    Get call w.heap i (key k.op.name) (.object i) 2 (.normal (.object r.fn),w.heap)

def Brand (k : Kind) (i j : ObjectId) (w : World S) :=
  k.op.proto = true → w.slots i .zonedDateTime = true ∧
    ∀ (f : ObjectId → List V → Heap S → Option (Outcome S V)),
      enter w.slots (.require .zonedDateTime) (.object i) [.object j] w.heap f =
        f i [.object j] w.heap

theorem ready (peer : Peer r w b i) (ok : setup k b = true) (proto : k.op.proto = true) :
    TemporalInvalid.Ready r w .zonedDateTime i := by
  cases b with
  | none =>
    rw [setup,decide_eq_true_eq] at ok
    cases ok
    cases proto
  | some p => exact (peer p rfl).1

structure Call (s : Bool) (r : Realm) (k : Kind) (b : Option Point) (i : ObjectId)
    (x : Text) (a : Item) (w t : World S) : Prop where
  listed : k.site.target.Listed
  lookup : TemporalBuiltin.Resolved s w.heap r.root r.fn k.site.target
  called : r.calls r.fn = true
  method : Method r k i w
  arguments : ∃ j u v choice, TemporalTypes.Made r w (a.civil.bag x) j u ∧
    Brand k i j u ∧ Copy r b i (first k a) u v ∧
    Convert v j a.civil x choice ∧
    (∀ why, choice = .invalid why → Part.year ∉ trace choice) ∧
    Finish s r k b i a x v t choice
  peer : Peer r t b i

theorem call (s : Bool) (h : State r k w) (peer : Peer r w b i)
    (good : setup k b = true) (ok : test k b x a = true) :
    ∃ t, Call s r k b i x a w t ∧ w.extendsHeap t := by
  obtain ⟨j,u,literal,plain,wu⟩ := TemporalTypes.made r w (a.civil.bag x)
  obtain ⟨v,cp,uv⟩ := copy (h.later wu) (peer.later wu) good (first k a)
    (fun yes => of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1)
  have wv := World.append wu uv
  obtain ⟨choice,_,hit⟩ := TemporalTransfer.some_hit ok
  have conv := converted (Bool.and_eq_true_iff.mp hit).1 (plain.preserved uv) (h.later wv).clean
  obtain ⟨t,done_,vt⟩ := finish s (h.later wv) (peer.later wv) good hit
  have wt := World.append wv vt
  refine ⟨t,⟨TemporalBuiltin.listed (by cases k <;> rfl),h.active.resolved s,
    h.active.callable,?_,⟨j,u,v,choice,literal,?_,cp,conv,?_,done_⟩,peer.later wt⟩,wt⟩
  · intro proto
    exact TemporalInvalid.Ready.method (ready peer good proto) h.active proto
  · intro proto
    have tag := ((ready peer good proto).preserved wu).branded
    exact ⟨tag,fun f => Objects.Temporal.accepted tag _ _ f⟩
  · intro why eq
    cases eq
    exact (stops conv).1

end JsProof.Test262.TemporalZoneBag
