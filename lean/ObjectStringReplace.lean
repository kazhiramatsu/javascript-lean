import ObjectStringTemplate

/-! Restore the gaps and perform GetSubstitution at each original
position. No rescan of generated text occurs. The proof exposes both
the source of each slice and the exact sequence of replacements. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Replacement
open Values (Text)
open Occurrence (At)

def gap (s : Text) (cursor i : Nat) := (s.drop cursor).take (i - cursor)

def assemble (s q template : Text) (cursor : Nat) : List Nat → Text
  | [] => s.drop cursor
  | i :: rest => gap s cursor i ++ (expand s q i template ++
      assemble s q template (i + q.length) rest)

inductive Segments (s q template : Text) : Nat → List Nat → Text → Prop where
  | stop : Segments s q template cursor [] (s.drop cursor)
  | step : cursor ≤ i → At s q i → Expands s q i template added →
      Segments s q template (i + q.length) rest tail →
      Segments s q template cursor (i :: rest) (gap s cursor i ++ (added ++ tail))

def applyText (m : Mode) (s q template : Text) := assemble s q template 0 (positions m s q)
def Replaced (m : Mode) (s q template value : Text) :=
  ∃ is, Matches s q m 0 is ∧ Segments s q template 0 is value

variable {s q template value : Text} {cursor start i : Nat} {m : Mode} {is : List Nat}

theorem Matches.segments (proof : Matches s q m start is) (lo : cursor ≤ start) :
    Segments s q template cursor is (assemble s q template cursor is) := by
  induction proof generalizing cursor with
  | done => exact .stop
  | one hit =>
    exact .step (Nat.le_trans lo hit.1) hit.2.1 (generates ..) .stop
  | more hit _ ih =>
    exact .step (Nat.le_trans lo hit.1) hit.2.1 (generates ..) (ih (progress ..).2)

theorem Segments.exact (proof : Segments s q template cursor is value) :
    assemble s q template cursor is = value := by
  induction proof with
  | stop => rfl
  | step _ _ added _ ih => rw [assemble,expand_iff.mpr added,ih]

theorem apply_iff : applyText m s q template = value ↔ Replaced m s q template value := by
  constructor
  · intro eq
    cases eq
    exact ⟨_,correct m s q,(correct m s q).segments (Nat.le_refl _)⟩
  · rintro ⟨is,found,built⟩
    rw [applyText,positions_iff.mpr found,built.exact]

theorem unchanged (absent : ∀ i, ¬At s q i) (m : Mode) (template : Text) :
    applyText m s q template = s := by
  have hit : Matches s q m 0 [] := .done (fun i _ => absent i)
  rw [applyText,positions_iff.mpr hit,assemble,List.drop_zero]

theorem restore (left : cursor ≤ i) (hit : At s q i) :
    gap s cursor i ++ (q ++ s.drop (i + q.length)) = s.drop cursor := by
  have right := List.take_append_drop q.length (s.drop i)
  rw [hit.2,List.drop_drop] at right
  have leftPart := List.take_append_drop (i - cursor) (s.drop cursor)
  rw [List.drop_drop,Nat.add_sub_of_le left] at leftPart
  rw [right]
  exact leftPart

theorem Segments.matched (proof : Segments s q [36,38] cursor is value) :
    value = s.drop cursor := by
  induction proof with
  | stop => rfl
  | step left hit added _ ih =>
    have captured : q = _ :=
      (List.append_nil q).symm.trans (expand_iff.mpr added)
    rw [← captured,ih,restore left hit]

theorem identity (m : Mode) (s q : Text) : applyText m s q [36,38] = s := by
  obtain ⟨_,_,proof⟩ := apply_iff.mp (rfl : applyText m s q [36,38] = _)
  exact proof.matched

end JsProof.Objects.Strings.Replacement
