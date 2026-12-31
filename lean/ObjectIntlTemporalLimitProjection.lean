import ObjectIntlTemporalLimitLookup
import ObjectIntlTemporalWallPattern

/-!
A locale-specific date layout may contain arbitrary literal, clock,
era and day-period parts. Erasing other fields preserves the earlier
matching data and a selected text fragment occurs in the full display.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalLimit
open Values (Text)
open NumberSpan (Item)
open Options (ascii)
open TemporalWall (render included inside)

def relevant (t : Text) := decide (t = ascii "year") || decide (t = ascii "month") ||
  decide (t = ascii "day")

def dateRows : List Item → List Item
  | [] => []
  | p::ps => if relevant p.kind then p::dateRows ps else dateRows ps

theorem retained {q : Query} (keep : relevant q.kind = true) (ps) :
    find q (dateRows ps) = find q ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [dateRows,find]
    cases h : relevant p.kind with
    | true => rw [ite_eq_left rfl,find,ih]
    | false =>
      have unequal : p.kind ≠ q.kind := by
        intro same
        rw [same,keep] at h
        cases h
      have missed : accepts q p = false := by
        rw [accepts,decide_eq_false unequal]
        rfl
      rw [missed,ite_eq_right (by decide : false ≠ true),ite_eq_right (by decide : false ≠ true),ih]

theorem middle {q : Query} {a b : Text} {ps} (located : find q ps = some (a ++ b)) :
    ∃ left right, render ps = left ++ b ++ right := by
  induction ps with
  | nil => cases located
  | cons p ps ih =>
    rw [find] at located
    cases result : accepts q p with
    | true =>
      rw [result,ite_eq_left rfl] at located
      exact ⟨a,render ps,by rw [render,Option.some.inj located]⟩
    | false =>
      rw [result,ite_eq_right (by decide : false ≠ true)] at located
      obtain ⟨x,y,h⟩ := ih located
      refine ⟨p.value ++ x,y,?_⟩
      rw [render,h,List.append_assoc,List.append_assoc,List.append_assoc]

theorem inString {q : Query} {a b : Text} {ps} (located : find q ps = some (a ++ b)) :
    included (render ps) b = .flag true := by
  obtain ⟨left,right,h⟩ := middle located
  rw [h]
  exact inside left b right

end JsProof.Objects.Intl.TemporalLimit
