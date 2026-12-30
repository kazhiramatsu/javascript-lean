import Test262DateInvalidISOUpdates

/-! The exception object is allocated after each invalidation. Both
the Date and RangeError survive all following calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateInvalidISO
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)

abbrev Clock := Nat → Reading

inductive History (tick : Clock) : Nat → World Unit → List Number → World Unit → Prop where
  | stop : History tick i w [] w
  | next : Invalidated w (tick i) n t → Observed t w.heap.nodes.length →
      DateRealm.Caught range t u → t.extendsHeap u →
      History tick (i+1) u ns last → History tick i w (n :: ns) last

def allowed : List Number → Bool
  | [] => true
  | n :: ns => decide (TimeClip.run n = .invalid) && allowed ns

variable {ns : List Number} {w t : World Unit} {i : Nat} {clock : Clock}

theorem History.result (h : History clock i w ns t) :
    w.extendsHeap t ∧ allowed ns = true := by
  induction h with
  | stop => exact ⟨⟨rfl,fun _ _ node => ⟨node,rfl⟩⟩,rfl⟩
  | next mark _ _ ex _ ih =>
    exact ⟨World.append mark.kept (World.append ex ih.1),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (TimeClip.run_iff.mpr mark.clipped),ih.2⟩⟩

theorem runs (pre : Active w) (ok : allowed ns = true) (tick : Clock) (atIndex : Nat) :
    ∃ u, History tick atIndex w ns u := by
  induction ns generalizing w atIndex with
  | nil => exact ⟨w,.stop⟩
  | cons n ns ih =>
    rw [allowed,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mark := invalidate pre (tick atIndex) ok.1
    have live := pre.keep mark.kept
    obtain ⟨u,caught,preserved⟩ := DateRealm.caught live.exception
    obtain ⟨last,history⟩ := ih (live.keep preserved) ok.2 (atIndex+1)
    exact ⟨last,.next mark (mark.observe pre) caught preserved history⟩

theorem runs_iff (pre : Active w) (tick : Clock) (atIndex : Nat) :
    (∃ u, History tick atIndex w ns u) ↔ allowed ns = true := by
  constructor
  · rintro ⟨_,h⟩
    exact h.result.2
  · exact fun ok => runs pre ok tick atIndex

end JsProof.Test262.DateInvalidISO
