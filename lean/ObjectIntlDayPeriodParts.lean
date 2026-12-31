import ObjectIntlDayPeriodDigits
import ObjectIntlDayPeriodCycle
import ObjectIntlDatePlainArray

/-!
FormatDateTimePattern for an English H12 host using ASCII digits
and one ordinary space. The source checks this exact separator for
both the string form and the partitioned form. The associated array
proof also tracks reads of length, numeric indices, type and value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DayPeriod
open Values (Text)
open ArrayJoin (item)
open DatePlain (Entry render Produced produced heap ids)
open Options (ascii)

def alone (label : Text) : List Entry := [⟨.column .period,label⟩]
def both (h : Nat) (label : Text) : List Entry :=
  [⟨.column .hour,spelled (hour12 h)⟩,⟨.literal,ascii " "⟩,⟨.column .period,label⟩]

def ReadLength (ps : List Entry) (n : Nat) := ∀ call,
  Get call (heap ps) 0 Assign.lengthKey (.object 0) 1
    (.normal (.primitive (.number (.ofNat n))),heap ps)

theorem readLength (ps n) (ok : ps.length = n) : ReadLength ps n := by
  intro call
  rw [← ok,← DatePlain.length ps 1]
  have node : (heap ps).node 0 = some (ArrayJoin.Dense.array id (ids 1 ps)) := rfl
  exact ⟨_,.own node (k:=Assign.lengthKey) (d:=Arrays.lengthDesc (ids 1 ps).length true) rfl,.data⟩

structure Output (h : Nat) (label : Text) : Prop where
  date : Sample h
  stringified : Test262.NumberText.render (.ofNat (sourceHour h)) = some (spelled (sourceHour h))
  period : render (alone label) = label
  numeric : render (both h label) = spelled (sourceHour h) ++ ascii " " ++ label
  first : Produced (alone label) ∧ ReadLength (alone label) 1
  second : Produced (both h label) ∧ ReadLength (both h label) 3
  checked : both h label = [⟨.column .hour,spelled (sourceHour h)⟩,
    ⟨.literal,ascii " "⟩,⟨.column .period,label⟩]

theorem output {h} (valid : h ∈ hours) (label : Text) : Output h label := by
  have clock := atHour valid
  refine ⟨clock,canonical valid,List.append_nil _ ,?_,⟨produced (by decide : 1 ≤ Arrays.maxLength),readLength _ _ rfl⟩,⟨produced (by decide : 3 ≤ Arrays.maxLength),
    readLength _ _ rfl⟩,?_⟩
  · change spelled (hour12 h) ++ (ascii " " ++ (label ++ [])) = _
    rw [clock.display,List.append_nil,List.append_assoc]
  · rw [both,clock.display]

theorem inRange {h : Nat} {label : Text} {xs : List Text}
    (hit : item xs h = some label) : h < xs.length := by
  induction xs generalizing h with
  | nil => cases hit
  | cons x xs ih =>
    cases h with
    | zero => exact Nat.succ_pos _
    | succ h => exact Nat.succ_lt_succ (ih hit)

def numbered : Nat → List Nat → Bool
  | _,[] => true
  | start,x::xs => decide (x = start) && numbered (start+1) xs

theorem member {xs start i} (ok : numbered start xs = true) (bound : i < xs.length) :
    start+i ∈ xs := by
  induction xs generalizing start i with
  | nil => exact False.elim (Nat.not_lt_zero _ bound)
  | cons x xs ih =>
    rw [numbered,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases i with
    | zero => rw [Nat.add_zero,←ok.1];exact .head _
    | succ i =>
      have m := ih ok.2 (Nat.lt_of_succ_lt_succ bound)
      rw [Nat.add_assoc,Nat.add_comm 1 i] at m
      exact .tail _ m

theorem everyHour {r : Durations} (good : r.count = 24) (w : Width) {h label}
    (hit : item (timeline w r) h = some label) : Output h label := by
  have bound := inRange hit
  rw [length,good] at bound
  have covered : numbered 0 hours = true := by kernel_rfl
  have hit := member (i:=h) covered bound
  rw [Nat.zero_add] at hit
  exact output hit label

end JsProof.Objects.Intl.DayPeriod
