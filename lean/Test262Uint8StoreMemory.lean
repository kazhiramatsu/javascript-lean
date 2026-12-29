import ObjectUint8Text
import Test262BufferMoveLaws

/-!
Transport from decoded octets to the existing Uint8Array lane and store semantics. Theorems cover every region preserving its prefix and tail, adjacent data in subarrays and all distinct buffers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Uint8Store
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Move JsProof.Objects.DataViews
open JsProof.Objects.Uint8Text

/-- Pointwise Uint8Array observations with the actual object identity,
element format, physical offset and agent byte order. -/
def Points (id : Nat) (le : Bool) (h : Bytes) : Nat → List Nat → Prop
  | _,[] => True
  | i,b::bs => peek id h le i = sizeValue b ∧ Points id le h (i+1) bs

theorem paint_total (id i : Nat) (h : Bytes) (ok : Octets xs) :
    ∃ t, paint id i xs h = some t := by
  induction xs generalizing h i with
  | nil => exact ⟨h,rfl⟩
  | cons b bs ih =>
    obtain ⟨oct,tail⟩ := octets_cons.mp ok
    let k := (lane id i true).write b h
    have store : write id i b h = some k := by rw [write,(BufferMove.encoded oct).1]
    obtain ⟨t,done⟩ := ih (i+1) k tail
    exact ⟨t,by rw [paint,store]; exact done⟩

variable {id i : Nat} {le : Bool} {h t : Bytes}

theorem first_read (done : Painted id le i (b::bs) h t) (oct : b < 256) :
    peek id t le i = sizeValue b := by
  obtain ⟨word,enc,read⟩ := done.head
  obtain ⟨raw,value⟩ := BufferMove.encoded oct
  rw [raw] at enc
  cases enc
  rw [peek,read,value]

theorem painted (done : Painted id le i xs h t) (good : Octets xs) :
    Points id le t i xs := by
  induction done with
  | nil => exact True.intro
  | cons enc store tail ih =>
    obtain ⟨oct,valid⟩ := octets_cons.mp good
    exact ⟨first_read (.cons enc store tail) oct,ih valid⟩

theorem Points.preserve (pre : Points id le h i xs)
    (beyond : ∀ j, i ≤ j → t id j = h id j) :
    Points id le t i xs := by
  induction xs generalizing i with
  | nil => exact True.intro
  | cons b bs ih =>
    obtain ⟨now,later⟩ := pre
    refine ⟨?_,ih later (fun j ge => beyond j (Nat.le_of_succ_le ge))⟩
    rw [peek,lane_read,beyond i (Nat.le_refl _),← lane_read id i le]
    exact now

theorem Points.replace (pre : Points id le h i (view ++ post))
    (writes : Painted id le i xs h t) (good : Octets xs)
    (fits : xs.length ≤ view.length) :
    Points id le t i ((xs ++ view.drop xs.length) ++ post) := by
  induction xs generalizing view h i with
  | nil => cases writes; exact pre
  | cons b bs ih =>
    cases view with
    | nil => exact False.elim (Nat.not_succ_le_zero _ fits)
    | cons x ys =>
      obtain ⟨oct,valid⟩ := octets_cons.mp good
      have first := first_read writes oct
      cases writes with
      | cons enc store tail =>
        have kept := pre.2.preserve (fun j ge => store.outside _ _ (.inr (.inr ge)))
        exact ⟨first,ih kept tail valid (Nat.le_of_succ_le_succ fits)⟩

theorem Points.writeWindow (pre : Points id le h i (before ++ (view ++ post)))
    (writes : Painted id le (i + before.length) xs h t)
    (good : Octets xs) (fits : xs.length ≤ view.length) :
    Points id le t i (before ++ ((xs ++ view.drop xs.length) ++ post)) := by
  induction before generalizing i with
  | nil => exact Points.replace (view := view) pre writes good fits
  | cons b bs ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add] at writes
    refine ⟨?_,ih pre.2 writes⟩
    rw [peek,lane_read,writes.earlier (Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
      (Nat.le_add_right _ _)),← lane_read id i le]
    exact pre.1

theorem not_touched (done : Painted id le i xs h t) {other j : Nat}
    (apart : other ≠ id ∨ j < i ∨ i + xs.length ≤ j) : t other j = h other j := by
  induction done with
  | nil => rfl
  | @cons v word i _ k vs t enc store rest ih =>
    have side : other ≠ id ∨ j < i ∨ i + 1 ≤ j := by
      rcases apart with diff | past | next
      · exact .inl diff
      · exact .inr (.inl past)
      · exact .inr (.inr (Nat.le_trans
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le vs.length)) i) next))
    refine Eq.trans (ih ?_) (store.outside _ _ side)
    rcases apart with diff | past | next
    · exact .inl diff
    · exact .inr (.inl (Nat.lt_succ_of_lt past))
    · rw [Nat.succ_add]
      exact .inr (.inr next)

end JsProof.Test262.Uint8Store
