import ObjectTemporalMonthReferenceOrdinal

/-!
The ISO reference rule has two opposite orderings. Express this as
a total order on days and prove its tie and composition laws without
depending on the order in which the calendar is traversed.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.MonthReference
open Values (Number Text)
open Civil
open CalendarYear (dateAt)

/-- The preferred ISO date is the latest through December 1972.
Only if this half of the window is empty do dates in 1973 or later
compete, in the opposite order. -/
def Preferred (a b : Int) :=
  (b < pivot → a < pivot ∧ b ≤ a) ∧ (pivot ≤ a → pivot ≤ b ∧ a ≤ b)

instance preferredDec (a b : Int) : Decidable (Preferred a b) := by
  unfold Preferred
  infer_instance

theorem reflexive (a : Int) : Preferred a a :=
  ⟨fun low => ⟨low,Int.le_refl _⟩,fun high => ⟨high,Int.le_refl _⟩⟩

theorem trans {a b c : Int} (ab : Preferred a b) (bc : Preferred b c) : Preferred a c :=
  ⟨fun low => ⟨(ab.1 (bc.1 low).1).1,Int.le_trans (bc.1 low).2 (ab.1 (bc.1 low).1).2⟩,
    fun high => ⟨(bc.2 (ab.2 high).1).1,Int.le_trans (ab.2 high).2 (bc.2 (ab.2 high).1).2⟩⟩

theorem total (a b : Int) : Preferred a b ∨ Preferred b a := by
  by_cases ha : a < pivot
  · by_cases hb : b < pivot
    · rcases Int.le_total b a with ba | ab
      · exact .inl ⟨fun _ => ⟨ha,ba⟩,fun x => False.elim (Int.not_le.mpr ha x)⟩
      · exact .inr ⟨fun _ => ⟨hb,ab⟩,fun x => False.elim (Int.not_le.mpr hb x)⟩
    · exact .inl ⟨fun x => False.elim (hb x),fun x => False.elim (Int.not_le.mpr ha x)⟩
  · by_cases hb : b < pivot
    · exact .inr ⟨fun x => False.elim (ha x),fun x => False.elim (Int.not_le.mpr hb x)⟩
    · rcases Int.le_total a b with ab | ba
      · exact .inl ⟨fun x => False.elim (hb x),fun _ => ⟨Int.le_of_not_gt hb,ab⟩⟩
      · exact .inr ⟨fun x => False.elim (ha x),fun _ => ⟨Int.le_of_not_gt ha,ba⟩⟩

theorem unique {a b : Int} (ab : Preferred a b) (ba : Preferred b a) : a = b := by
  by_cases ha : a < pivot
  · exact Int.le_antisymm (ba.1 ha).2 (ab.1 (ba.1 ha).1).2
  · have hi := ab.2 (Int.le_of_not_gt ha)
    exact Int.le_antisymm hi.2 (ba.2 hi.1).2

def choose : Option Int → Option Int → Option Int
  | none,v | v,none => v
  | some a,some b => if Preferred a b then some a else some b

def select (c : Code) (d : Nat) : List Period → Option Int
  | [] => none
  | p::xs => choose (p.atCode c d) (select c d xs)

end JsProof.Objects.Temporal.MonthReference
