import ObjectIntlSpeedPattern

/-!
Map and some on freshly produced dense part arrays. Each callback
observes one field. Mapping exhausts the input and joining with an empty
separator concatenates its values. Searching stops at the first unit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Speed
open Values (Text)
open Sign (Parts Piece part)
open Options (ascii)

inductive Mapped : Parts → List Text → Prop where
  | done : Mapped [] []
  | next {p : Piece} : Mapped more output → Mapped (p::more) (p.2::output)

inductive Found : Parts → Nat → Prop where
  | here {p : Piece} : p.1 = ascii "unit" → Found (p::more) 0
  | next {p : Piece} : p.1 ≠ ascii "unit" → Found more i → Found (p::more) (i+1)

theorem mapped (ps : Parts) : Mapped ps (ps.map Prod.snd) := by
  induction ps with
  | nil => exact .done
  | cons _ _ ih => exact .next ih

theorem found (start : Parts) (value : Text) (tail : Parts) :
    ∃ n, Found (start ++ part "unit" value :: tail) n := by
  induction start with
  | nil => exact ⟨_,.here rfl⟩
  | cons p _ ih =>
    by_cases hit : p.1 = ascii "unit"
    · exact ⟨_,.here hit⟩
    · obtain ⟨n,ih⟩ := ih
      exact ⟨_,.next hit ih⟩

theorem found_at {ps n} (yes : Found ps n) :
    n < ps.length ∧ (ps.any fun p => decide (p.1 = ascii "unit")) = true := by
  induction yes with
  | @here p more eq =>
    rw [List.any_cons,decide_eq_true eq]
    exact ⟨Nat.zero_lt_succ _,rfl⟩
  | next _ _ ih =>
    rw [List.any_cons,ih.2]
    exact ⟨Nat.succ_lt_succ ih.1,Bool.or_true _⟩

def Meter (ps : Parts) (s : Text) :=
  Mapped ps (ps.map Prod.snd) ∧ (ps.map Prod.snd).flatten = s ∧
  ∃ n, Found ps n ∧ n < ps.length ∧ (ps.any fun p => decide (p.1 = ascii "unit")) = true

theorem meter_of_unit {ps before value after} (eq : ps = before ++ part "unit" value :: after) :
    Meter ps (join ps) := by
  cases eq
  obtain ⟨n,hit⟩ := found before value after
  exact ⟨mapped _,values _,n,hit,found_at hit⟩

theorem meter (w : Width) (x : Sample) :
    Meter (parts .en .meter w x {}) (rendered .en .meter w x {}) := by
  let middle := x.numeral .en
  cases w with
  | short =>
    exact meter_of_unit (before:=middle ++ [part "literal" gap]) (value:=[109])
      (after:=[]) (by rw [List.append_assoc];rfl)
  | narrow => exact meter_of_unit (before:=middle) (value:=[109]) (after:=[]) rfl
  | long =>
    have spelling : field "unit" (if x.singular then ascii "meter" else ascii "meters") =
        [part "unit" (if x.singular then ascii "meter" else ascii "meters")] := by split <;> rfl
    apply meter_of_unit (before:=middle ++ [part "literal" gap])
      (value:=if x.singular then ascii "meter" else ascii "meters") (after:=[])
    change middle ++ ([part "literal" gap] ++ field "unit" (if x.singular then ascii "meter" else ascii "meters")) = _
    rw [spelling,List.append_assoc]

end JsProof.Objects.Intl.Speed
