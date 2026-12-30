import ObjectTemporalCalendarChangeArgument
import Test262TemporalPartialAccess
import Test262TemporalCalendarInputResult

/-!
Resolve withCalendar on a branded value. Use a different registered method
from with, in the same realm as all six argument factories.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarChange
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalBuiltin (ValueSlot Target)

def target (f : Family) : Target := .method f.name true "withCalendar"

structure Live (r : Realm) (e : TypeErrorInfo) (f : Family) (w : World S) : Prop where
  host : Home r e f w
  method : ∃ id, ValueSlot w.heap (r.prototype f) "withCalendar" id ∧ r.calls id = true
  getter : ∃ id, IntrinsicOwn.HasSlot w.heap (r.prototype f) (key "calendarId")
    (TemporalGetter.field id) ∧ r.calls id = true

theorem Live.more (h : Live r e f w) (ext : w.extendsHeap t) : Live r e f t := by
  obtain ⟨m,lookup,call⟩ := h.method
  obtain ⟨id,read,get⟩ := h.getter
  exact ⟨h.host.more ext,⟨m,TemporalBrand.keeps ext lookup,call⟩,
    ⟨id,TemporalBrand.keeps ext read,get⟩⟩

open TemporalPartial.Initial in
theorem initial (f : Family) (ok : receives f = true) : Live (realm f) err f world := by
  refine ⟨live f ?_,⟨35+slot f,⟨methodsFor f,?_,?_⟩,?_⟩,⟨41+slot f,⟨methodsFor f,?_,?_⟩,?_⟩⟩
  all_goals cases f <;> first | rfl | cases ok

structure Dispatch (strict : Bool) (r : Realm) (f : Family) (w : World S)
    (i : ObjectId) (args : List V) : Prop where
  registered : (target f).Listed
  method : ∃ fn, TemporalBuiltin.Resolved strict w.heap r.root fn (target f) ∧
    r.calls fn = true ∧
    ∀ call, Get call w.heap i (key "withCalendar") (.object i) 2 (.normal (.object fn),w.heap)
  check : ∀ (A : Type) (k : ObjectId → List V → Heap S → Option (Outcome S A)),
    enter w.slots (.require f) (.object i) args w.heap k = k i args w.heap

theorem dispatch (strict : Bool) (h : Live r e f w) (obj : Ready r w f i) (args : List V)
    (ok : receives f = true) : Dispatch strict r f w i args := by
  obtain ⟨id,lookup,call⟩ := h.method
  have site := h.host.global.site
  refine ⟨TemporalBuiltin.listed ?_,⟨id,
    TemporalBuiltin.resolved strict (.member site.first site.second lookup),call,?_⟩,
    fun _ k => accepted obj.branded args w.heap k⟩
  · cases f <;> first | rfl | cases ok
  obtain ⟨_,_,_,_,node⟩ := obj
  obtain ⟨_,base,own⟩ := lookup
  exact fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.data⟩

end JsProof.Test262.TemporalCalendarChange
