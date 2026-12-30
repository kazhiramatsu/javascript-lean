import Test262TemporalLunarUpdateView

/-!
Calendar slots travel with the allocated instances. An ordinary inherited
method access and brand check precede the field change. A zoned helper
argument also requires a fresh plain date-time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarUpdate
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed dateFields bag allRead readAll build Built)
open TemporalDistance (Host)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalMerge (Calendars put)
open TemporalDistance (Live)

variable {S : Type} {w t u : World S} {r : Host} {p : Params} {a b : DateValue}
  {i j : ObjectId} {store : Calendars}

structure Held (r : Host) (p : Params) (v : DateValue) (w : World S)
    (store : Calendars) (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some (r.prototype p.kind.family)}
  slot : w.internal i = some (payload p.kind v)
  brand : w.slots i p.kind.family
  calendar : store i = some p.system

theorem Held.keep (h : Held r p a w store i) (ex : w.extendsHeap t) :
    Held r p a t store i := by
  obtain ⟨node,slot⟩ := ex.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,?_,h.calendar⟩
  rw [World.slots,slot]
  exact h.brand

theorem Held.fresh (h : Held r p a w store i) (new : w.heap.node j = none) : i ≠ j := by
  intro eq
  rw [← eq,h.node] at new
  contradiction

theorem Held.other (h : Held r p a w store i) (ne : i ≠ j) :
    Held r p a w (put store j p.system) i := by
  refine ⟨h.node,h.slot,h.brand,?_⟩
  rw [put,ite_eq_right ne,h.calendar]

def Lookup (r : Host) (w : World S) (i : ObjectId) :=
  ∀ call, Get call w.heap i (GeneratorMeta.key "with") (.object i) 2
    (.normal (.object r.fn),w.heap)

theorem Held.lookup (h : Held r p a w store i) (live : Live r p w) : Lookup r w i := by
  intro call
  obtain ⟨obj,node,own⟩ := live.before.fields.live.global.site.method
  exact ⟨_,Search.parent h.node rfl rfl (.own node own),Objects.Read.data⟩

def Accepts (p : Params) (w : World S) (i arg : ObjectId) :=
  ∀ next : ObjectId → List Objects.Value → Heap S → Option (Outcome S Unit),
    Objects.Temporal.enter w.slots (.require p.kind.family) (.object i) [.object arg] w.heap next =
      next i [.object arg] w.heap

theorem Held.accepts (h : Held r p a w store i) (arg : ObjectId) : Accepts p w i arg :=
  fun next => accepted h.brand _ _ next

theorem assigned (p : Params) (store : Calendars) (made : Built r w p.kind a i t) :
    Held r p a t (put store i p.system) i := by
  obtain ⟨⟨_,_,node,slot,_⟩,brand⟩ := made
  rw [TemporalLunarDelta.family] at node
  exact ⟨node,slot,brand,ite_eq_left rfl⟩

def Projection (r : Host) (p : Params) (v : DateValue) (w t : World S) :=
  if p.kind = .zoned then ∃ j, Built r w (TemporalMerge.plain p.kind) v j t else t = w

theorem project (r : Host) (w : World S) {expected : View} (ok : Observed p a expected) :
    ∃ t, Projection r p a w t ∧ w.extendsHeap t := by
  unfold Projection
  by_cases h : p.kind = .zoned
  · obtain ⟨j,t,done,more⟩ := build r w ok.valid
    refine ⟨t,?_,more⟩
    rw [ite_eq_left h]
    exact ⟨j,done⟩
  · exact ⟨w,by rw [ite_eq_right h],World.unchanged w⟩

end JsProof.Test262.TemporalLunarUpdate
