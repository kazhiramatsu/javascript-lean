import ObjectIntlInfoData

/-!
getTextInfo and getWeekInfo allocate fresh ordinary records.
The result of getWeekInfo is allocated before its weekend array, and
contains an ordinary mutable reference to that subsequent allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Info
open Values (Text)
open Options (field ascii)
open ArrayCallback (indexValue)
variable {S : Type}

def textObject (p : ObjectId) (rtl : Option Bool) : Object :=
  let base : Object := {prototype:=some p}
  match rtl with
  | none => base
  | some b => base.put (field "direction") (.fresh (Locales.text (ascii (if b then "rtl" else "ltr"))))

def dayList (w : Week) := w.weekend.map fun day => indexValue day.ordinal
def weekend (p : ObjectId) (w : Week) := ArrayCallback.Dense.buffer (some p) (dayList w)
def weekObject (p arr : ObjectId) (w : Week) :=
  let base : Object := {prototype:=some p}
  (base.put (field "firstDay") (.fresh (indexValue w.firstDay.ordinal))).put
    (field "weekend") (.fresh (.object arr))

def weekState (h : Heap S) (p a : ObjectId) (w : Week) :=
  let start := allocated p h
  let tail := start.2.allocate (weekend a w)
  tail.2.setNode start.1 (weekObject p tail.1 w)

structure TextResult (h : Heap S) (p : ObjectId) (rtl : Option Bool) : Prop where
  fresh : h.node h.nodes.length = none
  node : (h.allocate (textObject p rtl)).2.node h.nodes.length = some (textObject p rtl)
  proto : (textObject p rtl).prototype = some p
  field : (textObject p rtl).own (field "direction") =
    rtl.map (fun b => .fresh (Locales.text (ascii (if b then "rtl" else "ltr"))))

theorem text_result (h : Heap S) (p : ObjectId) (rtl : Option Bool) : TextResult h p rtl := by
  refine ⟨Heap.allocate_fresh h (textObject p rtl),Heap.node_allocate h _,?_,?_⟩
  · cases rtl <;> rfl
  · cases rtl with
    | none => rfl
    | some => exact Object.own_put _ _ _

structure WeekResult (h : Heap S) (p a : ObjectId) (w : Week) : Prop where
  fresh : h.node h.nodes.length = none
  array : Arrays.literal (some a) ((dayList w).map some) = some (weekend a w)
  record : (weekState h p a w).node h.nodes.length = some (weekObject p (allocated p h).2.nodes.length w)
  kept : (weekState h p a w).node (allocated p h).2.nodes.length = some (weekend a w)
  proto : ∀ i, (weekObject p i w).prototype = some p
  first : ∀ i, (weekObject p i w).own (field "firstDay") = some (.fresh (indexValue w.firstDay.ordinal))
  days : ∀ i, (weekObject p i w).own (field "weekend") = some (.fresh (.object i))

theorem week_result (h : Heap S) (p a : ObjectId) (w : Week) : WeekResult h p a w := by
  refine ⟨Heap.allocate_fresh h {prototype:=some p},?_,?_,?_,fun _ => rfl,fun _ => ?_,fun _ => Object.own_put _ _ _⟩
  · have len : (dayList w).length ≤ Arrays.maxLength := by
      rw [dayList,List.length_map]; exact Nat.le_trans w.bounded (by decide)
    rw [Arrays.literal,List.length_map,ite_eq_left len]
    rfl
  · exact Heap.node_setNode (Heap.allocate_preserves (Heap.node_allocate h _) _) _
  · have diff : (allocated p h).2.nodes.length ≠ h.nodes.length := by
      unfold allocated Heap.allocate
      dsimp only
      rw [List.length_append]
      exact Nat.succ_ne_self _
    rw [weekState]
    exact (Heap.node_setNode_other _ diff _).trans (Heap.node_allocate _ _)
  · rw [weekObject,Object.own_put_other _ (by decide),Object.own_put]

end JsProof.Objects.Intl.Info
