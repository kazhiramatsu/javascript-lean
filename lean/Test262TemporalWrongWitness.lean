import Test262TemporalWrongModel

/-!
Concrete witnesses ensure that the accessor and constructor
assumptions can coexist with the live intrinsic method, both distinct
exception constructors and a clean object prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalWrong
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum Number)
open Like (Target Route)
open IntrinsicOwn (HasSlot)

namespace Example
open TemporalInvalid.Example (ctor box)
variable {S : Type} {r : Realm} {w z u : World S} {e : TypeErrorInfo}
  {s : Site} {i j : ObjectId} {t : Target} {k : Part} {route : Route}

theorem nilLookup (s : Site) (t : Target) (i n : ObjectId) (o : Object)
    (hit : (world s t).heap.node i = some o) (up : o.prototype = some n)
    (tidy : (world s t).heap.node n = some {}) (k : Part) (own : o.own k.key = none) :
    Absent (world s t) i k := ⟨2,.parent hit own up (.missing tidy rfl rfl)⟩

theorem blank (s : Site) (t : Target) :
    Blank (world s t) (additional s t) := by
  unfold additional
  split
  · refine ⟨⟨ctor s,rfl⟩,rfl,?_⟩
    intro k
    refine nilLookup s t 3 2 (ctor s) rfl ?_ rfl k ?_
    · rw [ctor]; split <;> rfl
    · unfold ctor
      cases h : s.op.proto with
      | true =>
        change (Object.put _ _ _).own k.key = _
        rw [Object.own_put_other _ (notProto k)]
        rfl
      | false =>
        change (Object.put _ _ _).own k.key = _
        rw [Object.own_put_other _ (other s.op k)]
        unfold TemporalBuiltin.Example.owner
        rw [Object.own_put_other _ (notProto k)]
        rfl
  · refine ⟨⟨auxiliary,rfl⟩,rfl,?_⟩
    intro k
    apply nilLookup s t 10 2 auxiliary rfl rfl rfl
    unfold auxiliary TemporalBuiltin.Example.owner
    rw [Object.own_put_other _ (notProto k)]
    rfl

theorem apart (t : Target) : Part.calendar.key ≠ (first t).key := by
  apply TemporalTypes.apart
  cases t <;> decide

theorem installed (s : Site) (t : Target) :
    Prototype (world s t) t ((realm s).prototype (owner t)) 12 := by
  have hit : (world s t).heap.node ((realm s).prototype (owner t)) = some (holder s t) := by
    change (world s t).heap.node (proto s (owner t)) = _
    rw [proto]; split <;> rfl
  refine ⟨rfl,?_,⟨holder s t,hit,Object.own_put _ _ _⟩⟩
  intro k member
  unfold leading at member
  split at member
  · cases member
  have eq := List.mem_singleton.mp member
  subst k
  have parent : (world s t).heap.node 1 = some ordinary := rfl
  refine ⟨2,.parent hit ?_ rfl (.missing parent (clean .calendar) rfl)⟩
  rw [holder,Object.own_put_other _ (apart t)]
  unfold box TemporalBuiltin.Example.box
  rw [Object.own_put_other _ (other s.op .calendar)]
  rfl

theorem library (s : Site) (t : Target) :
    Library (world s t) (realm s) t (additional s t) 12 := by
  refine ⟨⟨ordinary,rfl,rfl,clean⟩,?_,?_,blank s t,installed s t,?_,rfl⟩
  · refine ⟨root s t,rfl,?_⟩
    unfold root additional
    split
    next same =>
      rw [← (show key s.family.name = key (owner t).name from same)]
      exact Object.own_put _ _ _
    · exact Object.own_put _ _ _
  · change TemporalBuiltin.PrototypeSlot _ _ (proto s (owner t))
    unfold additional proto
    split
    next same =>
      rw [← atSite s]
      exact (global s t).site.second
    · exact ⟨auxiliary,rfl,Object.own_put _ _ _⟩
  · unfold additional
    split <;> rfl

end Example

end JsProof.Test262.TemporalWrong
