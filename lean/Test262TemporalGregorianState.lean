import Test262TemporalGregorianInput

/-!
Attach a separate calendar and zone record to the fresh identity.
The getter runs on the original receiver after the inherited access
and brand check. No identifier on an older object can change.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalGregorian
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalAccessor (Row Realm Source Site Live Lookup)
open Objects.Temporal.Gregorian (Zone)
open Projection (Scalar)

variable {S : Type} {r : Realm} {s : Site} {w t : World S}
  {i : ObjectId} {v : Payload} {z : Zone} {x : Scalar}

structure Entry where
  calendar : Text
  zone : Zone

abbrev Entries := ObjectId → Option Entry

def add (σ : Entries) (i : ObjectId) (z : Zone) : Entries :=
  fun j => if j = i then some ⟨Gregorian.id,z⟩ else σ j

theorem hit (σ : Entries) (i : ObjectId) (z : Zone) :
    add σ i z i = some ⟨Gregorian.id,z⟩ := by rw [add,ite_eq_left rfl]

theorem keep {j o} (σ : Entries) (z : Zone) (made : World.Created w r.proto v i t)
    (old : w.heap.node j = some o) : add σ i z j = σ j := by
  have sep : j ≠ i := by
    intro h
    subst j
    rw [made.2.1] at old
    contradiction
  rw [add,ite_eq_right sep]

def native (s : Site) (w : World S) (σ : Entries) (j : ObjectId) (_ : List V)
    (h : Heap S) : Option (Outcome S V) := do
  let data ← w.internal j
  let entry ← σ j
  guard (entry.calendar = Gregorian.id)
  let val ← Gregorian.read data entry.zone s.field
  return (.normal val.value,h)

def dispatch (r : Realm) (s : Site) (w : World S) (σ : Entries) : Calls S :=
  fun fn recv args h =>
    if fn = r.getter then
      (enter w.slots (.require s.family) recv args h (native s w σ)).getD (.typeError,h)
    else (.typeError,h)

structure Obtained (r : Realm) (s : Site) (w : World S) (σ : Entries)
    (i : ObjectId) (x : Scalar) : Prop where
  entry : enter w.slots (.require s.family) (.object i) [] w.heap (native s w σ) =
    some (.normal x.value,w.heap)
  inherited : Get (dispatch r s w σ) w.heap i (key s.field) (.object i) 2 (.normal x.value,w.heap)
  any : ∀ call : Calls S, call r.getter (.object i) [] w.heap = (.normal x.value,w.heap) →
    Get call w.heap i (key s.field) (.object i) 2 (.normal x.value,w.heap)

theorem obtained (live : Live r s t) (σ : Entries) (made : World.Created w r.proto v i t)
    (family : v.family = s.family) (eq : Gregorian.read v z s.field = some x) :
    Obtained r s t (add σ i z) i x := by
  obtain ⟨_,_,node,slot,brand,_,_⟩ := made
  rw [family] at brand node
  have call : enter t.slots (.require s.family) (.object i) [] t.heap (native s t (add σ i z)) =
      some (.normal x.value,t.heap) := by
    rw [accepted brand,native,slot]
    dsimp only [Bind.bind,Option.bind]
    rw [hit]
    change (Gregorian.read v z s.field).bind _ = _
    rw [eq]
    rfl
  have any : ∀ fn : Calls S, fn r.getter (.object i) [] t.heap = (.normal x.value,t.heap) →
      Get fn t.heap i (key s.field) (.object i) 2 (.normal x.value,t.heap) := by
    intro fn hit
    obtain ⟨_,parent,own⟩ := live.field
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← hit]
    exact Objects.Read.getter
  refine ⟨call,any _ ?_,any⟩
  rw [dispatch,ite_eq_left rfl,call]
  rfl

end JsProof.Test262.TemporalGregorian
