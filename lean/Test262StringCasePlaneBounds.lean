import Test262StringCasePointConvert

/-! Validate a uniform bound on the number of Unicode scalars output by
the two standard tables. Single-code-unit inputs include lone surrogates.
They are encoded, transformed and returned without repairing the input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringCasePlane
open Objects
open Values (Text Number)
open Strings.Casing (Direction)

open Strings.Casing (Table Points units Direct units_valid)
open StringCasePoint (converted_point representable)

def short : Table → Bool
  | .empty => true
  | .node _ _ _ _ extra left right =>
    decide (extra.length ≤ 2) && (short left && short right)

theorem table_short (d : Direction) : short d.table = true := by
  cases d <;> decide

theorem result_short (t : Table) (ok : short t = true) (i : Nat) :
    (t.read i).length ≤ 3 := by
  induction t with
  | empty => exact Nat.le_trans (Nat.le_refl 1) (by decide)
  | node low high base alternate extra left right ih jh =>
    rw [short,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at ok
    rw [Table.read]
    split
    · exact ih ok.2.1
    split
    · exact jh ok.2.2
    split
    · exact Nat.succ_le_succ (of_decide_eq_true ok.1)
    · exact Nat.le_trans (Nat.le_refl 1) (by decide)

theorem units_limit (ns : Points) : (units ns).length ≤ ns.length * 2 := by
  induction ns with
  | nil => exact Nat.le_refl 0
  | cons n ns ih =>
    have bound : (Text.encode n).length ≤ 2 := by
      rw [Text.encode]
      split <;> simp only [List.length_cons,List.length_nil] <;> decide
    rw [units,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih bound

def output (d : Direction) (i : Nat) : Text := units (d.table.read i)

theorem input_limit {i : Nat} (h : i < 65536) : i < 0x110000 :=
  Nat.lt_trans h (by decide)

theorem small {i : Nat} (h : i < 65536) : Text.encode i = [i] := by
  rw [Text.encode,ite_eq_left h]

theorem direct (d : Direction) {i : Nat} (h : i < 65536) :
    Direct d [i] (output d i) := by
  have input := input_limit h
  rw [← small h]
  have size := Nat.le_trans (units_limit _) (Nat.mul_le_mul_right 2
    (result_short d.table (table_short d) i))
  exact ⟨representable input,Strings.Casing.transform_iff.mp (converted_point input d),
    units_valid (Table.bounded d.valid input),Nat.le_trans size (by decide)⟩

theorem constructed {i : Nat} (h : i < 65536) (st : StringScripts.World) :
    StringCodes.Walk StringCalls.ops .units st [] [StringPointBulk.numeric i]
      (.text [i],st) := by
  have bound : (Int.ofNat i).natAbs ≤ 2^53 := Nat.le_trans (Nat.le_of_lt h) (by decide)
  have eq : (i : Int) = DataViews.integral (.ofNat i) % 65536 := by
    rw [show Number.ofNat i = Number.ofInt (Int.ofNat i) from rfl,
      DataViews.integral_exact bound]
    exact (Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr h)).symm
  have valid := representable (input_limit h)
  rw [small h] at valid
  exact .more (StringPointBulk.converted _ _) (.one eq) (.done valid)

end JsProof.Test262.StringCasePlane
