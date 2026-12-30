import Test262TemporalWeekFieldsRecord

/-!
Prototype reads for yearOfWeek and weekOfYear. After the receiver
brand check, this variant of TemporalAccessor.obtained reads both the
calendar slot and the numeric slots from the constructed receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalWeekFields
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalAccessor (Realm Site Live)
open TemporalCalendarMismatch (Entry Loaded Stored Made readCalendar loaded represented make
  attach canonical)
open CalendarId (Host)
open TemporalLex (Reader take word string)
open Assign (bind_some_iff)
open GeneratorMeta (guarded)

/-- Only the shared constructor, array and prototype slots are used by
the allocators. Getter dispatch uses the accessor realm below. -/
def allocation (r : Realm) (arrayProto : ObjectId) : TemporalInvalid.Realm :=
  ⟨⟨r.root,r.root,arrayProto,r.ctor,r.proto,r.getter,r.calls⟩,r.root,r.root⟩

variable {S : Type} {r : Realm} {s : Site} {w t : World S}
  {i : ObjectId} {v : Payload} {x : V} {ids : TemporalCalendarMismatch.Slots} {id : Text}

def native (s : Site) (ids : TemporalCalendarMismatch.Slots) (w : World S) (j : ObjectId) (_ : List V)
    (h : Heap S) : Option (Outcome S V) := do
  let data ← w.internal j
  let calendar ← ids j
  let val ← project data calendar s.field
  return (.normal val,h)

def dispatch (r : Realm) (s : Site) (ids : TemporalCalendarMismatch.Slots) (w : World S) : Calls S :=
  fun fn recv args h =>
    if fn = r.getter then
      (enter w.slots (.require s.family) recv args h (native s ids w)).getD (.typeError,h)
    else (.typeError,h)

structure Obtained (r : Realm) (s : Site) (ids : TemporalCalendarMismatch.Slots) (t : World S) (i : ObjectId) (x : V) : Prop where
  called : enter t.slots (.require s.family) (.object i) [] t.heap (native s ids t) =
    some (.normal x,t.heap)
  inherited : Get (dispatch r s ids t) t.heap i (key s.field) (.object i) 2 (.normal x,t.heap)
  any : ∀ call : Calls S, call r.getter (.object i) [] t.heap = (.normal x,t.heap) →
    Get call t.heap i (key s.field) (.object i) 2 (.normal x,t.heap)

theorem obtained (live : Live r s t) (made : World.Created w r.proto v i t)
    (family : v.family = s.family) (seen : ids i = some id)
    (eq : project v id s.field = some x) :
    Obtained r s ids t i x := by
  obtain ⟨_,_,node,slot,brand,_,_⟩ := made
  rw [family] at brand node
  have call : enter t.slots (.require s.family) (.object i) [] t.heap (native s ids t) =
      some (.normal x,t.heap) := by
    rw [accepted brand,native,slot]
    dsimp only [Bind.bind,Option.bind]
    rw [seen]
    dsimp only [Bind.bind,Option.bind]
    rw [eq]
    rfl
  have any : ∀ fn : Calls S, fn r.getter (.object i) [] t.heap = (.normal x,t.heap) →
      Get fn t.heap i (key s.field) (.object i) 2 (.normal x,t.heap) := by
    intro fn hit
    obtain ⟨_,parent,own⟩ := live.field
    refine ⟨_,Search.parent node rfl rfl (.own parent own),?_⟩
    rw [← hit]
    exact Objects.Read.getter
  refine ⟨call,any _ ?_,any⟩
  rw [dispatch,ite_eq_left rfl,call]
  rfl

theorem wrong_family (ids : TemporalCalendarMismatch.Slots) (w : World S) (s : Site) (v : Payload) (r : Realm)
    (made : World.Created w r.proto v i t) (bad : s.family ≠ v.family) :
    enter t.slots (.require s.family) (.object i) [] t.heap (native s ids t) =
      some (.typeError,t.heap) := by
  apply rejected
  exact made.2.2.2.2.2.1 _ bad

end JsProof.Test262.TemporalWeekFields
