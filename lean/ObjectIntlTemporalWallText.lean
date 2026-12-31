import ObjectIntlTemporalWallOrder
import ObjectStringSearch

/-!
Substring assertions are about raw UTF-16 code units. An occurrence
can span several format components. The exclusion argument uses a
local property of the English date spellings, independently of where
the expected substring occurs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWall
open Values (Text)
open Strings (Search)
open Strings.Occurrence (At)

def included (subject query : Text) := Search.answer subject query .nan .includes

theorem inside (a q b : Text) : included (a ++ q ++ b) q = .flag true := by
  rw [included,Search.answer]
  apply congrArg Values.Datum.flag
  apply (Search.matches_any _).mpr
  refine ⟨a.length,?_,?_⟩
  · rw [Search.nan];exact Nat.zero_le _
  · rw [At,List.append_assoc,List.drop_left,List.take_left,List.length_append,
      List.length_append]
    exact ⟨Nat.add_le_add_left (Nat.le_add_right _ _) _,rfl⟩

-- A numeral 3 can occur as the day 30 or the month 3 before /.
-- All other units are unrestricted.
def Context : Text → Prop
  | [] => True
  | x::xs => (x = 51 → xs.head? = some 48 ∨ xs.head? = some 47) ∧ Context xs

theorem skipped {xs : Text} (okay : Context xs) (i : Nat) : Context (xs.drop i) := by
  induction i generalizing xs with
  | zero => exact okay
  | succ i ih =>
    cases xs with
    | nil => trivial
    | cons a as => exact ih okay.2

theorem excludes {q : Text} {n : Nat} (no : n ≠ 48 ∧ n ≠ 47) (xs : Text)
    (safe : Context xs) (k : Nat) : ¬ At xs (51::n::q) k := by
  intro found
  have agree := found.2
  have keep := skipped safe k
  generalize xs.drop k = tail at agree keep
  cases tail with
  | nil => cases agree
  | cons a rest =>
    cases rest with
    | nil => cases agree
    | cons b rs =>
      change a::b::(rs.take q.length) = _ at agree
      have heads := List.cons.inj agree
      have second := (List.cons.inj heads.2).1
      rcases keep.1 heads.1 with zero|slash
      · exact no.1 (second.symm.trans (Option.some.inj zero))
      · exact no.2 (second.symm.trans (Option.some.inj slash))

theorem omitted {xs} (safe : Context xs) (s : Site) :
    included xs s.avoid = .flag false := by
  rw [included,Search.answer]
  apply congrArg Values.Datum.flag
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨i,_,seen⟩ := (Search.matches_any _).mp yes
  unfold Site.avoid at seen
  cases h : s.city <;> rw [h] at seen
  case apia => exact excludes (n:=49) (q:=[]) (by decide) xs safe i seen
  case la => exact excludes (n:=58) (q:=[48,48]) (by decide) xs safe i seen

end JsProof.Objects.Intl.TemporalWall
