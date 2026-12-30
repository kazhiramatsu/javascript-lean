import Test262DateInvalidISORealm

/-! Construct and invalidate a Date at an arbitrary clock reading. The
numeric and text observations are consequences of this same updated
heap. Observations from one path need not be executed on the other. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidISO
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

def written (w : World Unit) (x : Reading) :=
  (fresh w x).put w.heap.nodes.length .invalid

structure Invalidated (w : World Unit) (x : Reading) (n : Number) (t : World Unit) : Prop where
  construct : DateRealm.Created realm w (millis x) w.heap.nodes.length (fresh w x)
  setter : Bound (fresh w x) w.heap.nodes.length (key "setTime") 24
  number : ∀ ops, Strings.toNumber ops (fresh w x).heap (ClipWrite.arg n) =
    some (.normal n,(fresh w x).heap)
  clipped : TimeClip.Clips n .invalid
  stores : ClipWrite.Steps (fresh w x) (.object w.heap.nodes.length) n (.normal .invalid) t
  unchanged : t.heap = (fresh w x).heap
  stored : DateRealm.Holds realm t w.heap.nodes.length .invalid
  kept : w.extendsHeap t

structure Observed (w : World Unit) (i : ObjectId) : Prop where
  setValue : Epoch.invalid.value = ClipWrite.arg .nan
  sameNumber : Number.sameValue .nan .nan = true
  accessor : DateRealm.Resolved realm .getTime w i
  time : enter w (.object i) [] (getter .getTime) = some (.normal .invalid,w)
  method : DateValueSlot.ValueRead realm 18 w i .invalid
  primitive : DateValueSlot.invoke w i = some (ClipWrite.arg .nan,w)
  iso : Bound w i ToJSON.isoKey 17
  exception : ISO.Steps w (.object i) .rangeError
  executable : ISO.run w (.object i) = some .rangeError

variable {w t : World Unit} {x : Reading} {n : Number}

theorem invalidate (start : Active w) (clock : Reading) (invalid : TimeClip.run n = .invalid) :
    Invalidated w clock n (written w clock) := by
  have created := allocated start clock
  obtain ⟨step,slot,unchanged,frame⟩ := ClipWrite.update created.holds.slot invalid
  have next := start.keep created.extendsOld
  refine ⟨created,bound created.holds rfl next.setter,fun ops => ClipWrite.to_number ops _ _,
    TimeClip.run_iff.mp invalid,step,unchanged,⟨created.holds.node,slot,trivial⟩,
    created.extendsOld.1,fun j v node => ?_⟩
  have disjoint : j ≠ w.heap.nodes.length := by
    intro eq
    rw [eq,created.fresh] at node
    cases node
  obtain ⟨same,old⟩ := created.extendsOld.2 j v node
  exact ⟨same,(frame _ disjoint).trans old⟩

theorem Invalidated.observe (proof : Invalidated w x n t) (h : Active w) :
    Observed t w.heap.nodes.length := by
  have next := h.keep proof.kept
  have tc : ISO.run t (.object w.heap.nodes.length) = some .rangeError :=
    ISO.present proof.stored.slot
  have v : DateValueSlot.invoke t w.heap.nodes.length = some (Epoch.invalid.value,t) := by
    rw [DateValueSlot.invoke,proof.stored.slot]
    rfl
  exact ⟨rfl,rfl,DateRealm.resolved next.live proof.stored,
    (same_heap (m:=.getTime) (out:=.invalid) proof.stored.slot rfl).1,
    ⟨proof.stored,rfl,(bound proof.stored rfl next.value).2,v⟩,v,
    bound proof.stored rfl next.iso,ISO.sound tc,tc⟩

theorem valid_never (h : Invalidated w x n t) :
    ∀ i, TimeClip.run n ≠ .finite i := by
  intro i
  rw [TimeClip.run_iff.mpr h.clipped]
  intro eq
  cases eq

end JsProof.Test262.DateInvalidISO
