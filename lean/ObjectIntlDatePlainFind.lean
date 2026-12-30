import ObjectIntlDatePlainLayout

/-!
Dense DateTimeFormat parts have pure own fields. Array.prototype.find tests each type in order and only reads the selected value. Multiple matches are permitted. The host supplies non-empty marked labels on the ordinary pattern.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DatePlain
open Values (Text Number)
open Options (ascii)

def lookup : List Entry → Option Text
  | [] => none
  | e::tail => if e.key.text = ascii "timeZoneName" then some e.text else lookup tail

inductive First : List Entry → Text → Prop where
  | found (e : Entry) (tail) : e.key.text = ascii "timeZoneName" → First (e::tail) e.text
  | more (e : Entry) : e.key.text ≠ ascii "timeZoneName" → First xs out → First (e::xs) out

theorem first_iff {xs : List Entry} {s} : lookup xs = some s ↔ First xs s := by
  constructor
  · induction xs with
    | nil => intro h;cases h
    | cons e tail ih =>
      rw [lookup]
      split
      · intro h; cases h; exact .found _ _ ‹_›
      · intro h;exact .more _ ‹_› (ih h)
  · intro path
    induction path with
    | found _ _ yes => rw [lookup,ite_eq_left yes]
    | more _ no _ ih => rw [lookup,ite_eq_right no,ih]

def Marked (xs : List Entry) : Prop :=
  (∃ e ∈ xs, e.key = zone) ∧
  ∀ e ∈ xs, e.key = zone → ∃ c t, distinguished c ∧ e.text = c::t

theorem select {xs} (ready : Marked xs) :
    ∃ c t, distinguished c ∧ First xs (c::t) := by
  induction xs with
  | nil => obtain ⟨_,h,_⟩ := ready.1;cases h
  | cons e xs ih =>
    by_cases zoneHere : e.key = zone
    · obtain ⟨c,t,d,eq⟩ := ready.2 e (.head _) zoneHere
      refine ⟨c,t,d,?_⟩
      rw [← eq]
      exact .found _ _ ((zone_name _).mpr zoneHere)
    have later : Marked xs := by
      refine ⟨?_,fun v hit => ready.2 v (.tail _ hit)⟩
      obtain ⟨v,hit,yes⟩ := ready.1
      cases hit with
      | head => exact False.elim (zoneHere yes)
      | tail _ hit => exact ⟨v,hit,yes⟩
    obtain ⟨c,t,d,walk⟩ := ih later
    exact ⟨c,t,d,.more _ (fun h => zoneHere ((zone_name _).mp h)) walk⟩

def Searched (base parts : List Entry) :=
  ∃ label, lookup base = some label ∧ First base label ∧
    Strings.Search.answer (render parts) label .nan .indexOf = .number (Number.ofInt (-1))

theorem searched {base parts} (labels : Marked base) (chars : Independent parts) :
    Searched base parts := by
  obtain ⟨c,t,head,path⟩ := select labels
  exact ⟨c::t,first_iff.mpr path,path,not_found (separated chars) head _ _⟩

end JsProof.Objects.Intl.DatePlain
