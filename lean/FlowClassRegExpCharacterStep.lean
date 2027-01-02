import FlowClassRegExpCharacterInput

/-! The anchored branch stops on the first mismatch, while an unanchored
    search stops on the first match. Both consume the same input step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.EscapeMatcher
open Objects EscapedClasses
open RegExpFold (Alphabet)
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine Code effect sequence)
open JsProof.RegExp.Property.FlowMatch (peek peek_eq)

variable {s r : Text} {m : Alphabet} {n : Nat} {e : Escape}

theorem all_iff (next : Step m s n r) : All m e s ↔ Escape.includes e n ∧ All m e r := by
  constructor
  · intro valid
    cases valid with
    | empty => exact (no_step next).elim
    | more other hit tail =>
      obtain ⟨rfl,rfl⟩ := next.unique other
      exact ⟨hit,tail⟩
  exact fun h => .more next h.1 h.2

theorem found_iff (next : Step m s n r) :
    Found m e s ↔ Escape.includes e n ∨ Found m e r := by
  constructor
  · intro valid
    cases valid with
    | here other hit =>
      obtain ⟨rfl,_⟩ := next.unique other
      exact .inl hit
    | later other tail =>
      obtain ⟨_,rfl⟩ := next.unique other
      exact .inr tail
  rintro (hit|tail)
  · exact .here next hit
  exact .later next tail

def Tests (m : Alphabet) (e : Escape) (anchored : Bool) (s : Text) : Prop :=
  if anchored then All m e s else Found m e s

theorem following (next : Step m s n r) (mode : Bool) :
    Tests m e mode s ↔
      if includes e n = mode then Tests m e mode r else includes e n = true := by
  cases mode
  · change Found m e s ↔ _
    rw [found_iff next,← includes_iff]
    cases includes e n with
    | true => exact ⟨fun _ => rfl,fun _ => .inl rfl⟩
    | false => exact ⟨fun h => h.resolve_left (by decide),fun h => .inr h⟩
  change All m e s ↔ _
  rw [all_iff next,← includes_iff]
  cases includes e n with
  | true => exact ⟨And.right,fun hit => ⟨rfl,hit⟩⟩
  | false => exact ⟨And.left,fun h => by cases h⟩

theorem stopped (no : take m s = none) (mode : Bool) :
    Tests m e mode s ↔ (mode && s.isEmpty) = true := by
  have lost {i tail} (step : Step m s i tail) : False := by
    rw [take_iff.mpr step] at no
    cases no
  cases mode
  · change Found m e s ↔ _
    constructor
    · intro hit
      cases hit with
      | here step _ | later step _ => exact (lost step).elim
    intro impossible
    cases impossible
  change All m e s ↔ _
  constructor
  · intro ok
    cases ok with
    | empty => rfl
    | more step _ _ => exact (lost step).elim
  intro empty
  cases s with
  | nil => exact .empty
  | cons => cases empty

end JsProof.Flow.EscapeMatcher
