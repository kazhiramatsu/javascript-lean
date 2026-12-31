import Test262IntlNumberSpanProbe

/-!
After inspecting entry k, the two arrays, the complete reference
records and all as-yet unvisited actual records remain live.
Identity separation follows from append-only allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


open Classes (Store)
open Intl.NumberSpan (Item entry buffer create created keep allocated)
open ArrayJoin (item)
open IntlPluralProperties (Checked)

structure Live (h : Store) (a b : ObjectId) (ps : List Item) (k : Nat) : Prop where
  separate : a+1+ps.length = b
  left : h.node a = some (buffer a ps)
  right : h.node b = some (buffer b ps)
  actual : ∀ j p, k ≤ j → item ps j = some p → h.node (a+1+j) = some (entry p)
  expected : ∀ j p, item ps j = some p → h.node (b+1+j) = some (entry p)

theorem live (h : Store) (ps : List Item) :
    Live (create (create h ps) ps) h.nodes.length (create h ps).nodes.length ps 0 := by
  have a := created h ps
  have b := created (create h ps) ps
  exact ⟨(allocated h ps).symm,keep a.receiver ps,b.receiver,
    fun j p _ seen => keep (a.values j p seen) ps,b.values⟩

variable {h t : Store} {a b k j : Nat} {ps : List Item} {p : Item}

theorem space (ok : Live h a b ps k) (lt : k < ps.length) : a+1+k < b :=
  ok.separate ▸ Nat.add_lt_add_left lt (a+1)

theorem after (ok : Live h a b ps k) (lt : k < ps.length)
    (done : Checked (a+1+k) h (requests p) t) : Live t a b ps (k+1) := by
  have below : a+1+k < b := space ok lt
  have aa : a < a+1+k := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)
  refine ⟨ok.separate,(done.preserved (Nat.ne_of_lt aa)).trans ok.left,
    (done.preserved (Nat.ne_of_gt below)).trans ok.right,?_,?_⟩
  · intro j v later hit
    have ne : a+1+j ≠ a+1+k := Nat.ne_of_gt (Nat.add_lt_add_left later (a+1))
    exact (done.preserved ne).trans (ok.actual j v (Nat.le_of_lt later) hit)
  · intro j v hit
    have later : b < b+1+j := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)
    have ne : b+1+j ≠ a+1+k := Nat.ne_of_gt (Nat.lt_trans below later)
    exact (done.preserved ne).trans (ok.expected j v hit)

end JsProof.Test262.IntlNumberSpan
