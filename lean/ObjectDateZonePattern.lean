import ObjectRegExpParentheses
import ObjectDateDisplayFields

/-! A checked prefix and an optional UTF-16 timezone name.
The only condition on an included name is nonempty single-line
text. The separate String-size bound applies to the full display. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
namespace JsProof.Objects.Dates.ZonePattern
open Values (Text Number)
open Display (Style spell Fields zoneName)
open RegExpCore RegExpCore.Consumption

def localClock : Style → Bool
  | .full | .clock => true
  | .calendar | .universal => false

def Name : Option Text → Prop
  | none => True
  | some s => s ≠ [] ∧ singleLine s = true

def shape (p : Pattern) (i : Nat) := Pattern.seq (.seq p (suffix i)) (.position true)

def leading (c : Code) : Option Pattern :=
  match c.pattern with
  | .seq (.seq p q) (.position true) =>
    if q = suffix c.captures then some p else none
  | _ => none

def supports (c : Code) (s : Text) :=
  (leading c).any fun p =>
    decide (c.fold = false ∧ c.stateful = false ∧ c.captures < Arrays.maxLength) &&
    (Consumption.take p true s).any List.isEmpty

theorem split {m} (localTime : localClock m = true) (f : Fields) (name : Option Text) :
    spell f name m = spell f none m ++ zoneName name := by
  cases m with
  | calendar | universal => cases localTime
  | full | clock =>
    have omitted : zoneName none = [] := rfl
    rw [spell,spell,Display.zone,Display.zone,omitted,List.append_nil,← List.append_assoc]

theorem shaped {c p} (ok : leading c = some p) : c.pattern = shape p c.captures := by
  unfold leading at ok
  cases hp : c.pattern with
  | seq a b =>
    cases a with
    | seq q r =>
      cases b with
      | position last =>
        cases last with
        | true =>
          rw [hp] at ok
          by_cases e : r = suffix c.captures
          · subst r
            simp only at ok
            cases ok; rfl
          · simp only [ite_eq_right e] at ok
            cases ok
        | false => rw [hp] at ok;cases ok
      | _ => rw [hp] at ok;cases ok
    | _ => rw [hp] at ok;cases ok
  | _ => rw [hp] at ok;cases ok

structure Accepted (c : Code) (s : Text) : Prop where
  plain : c.fold = false
  stationary : c.stateful = false
  small : c.captures < Arrays.maxLength
  selected : ∀ n, ∃ a, c.seek s n = some a

theorem selected {c : Code} {s name} (ok : supports c s = true) (tidy : Name name) :
    Accepted c (s ++ zoneName name) := by
  unfold supports at ok
  cases pat : leading c with
  | none => rw [pat] at ok; cases ok
  | some p =>
    rw [pat] at ok
    obtain ⟨state,ok⟩ := Bool.and_eq_true_iff.mp (show
      decide (c.fold = false ∧ c.stateful = false ∧ c.captures < Arrays.maxLength) &&
      (Consumption.take p true s).any List.isEmpty = true from ok)
    obtain ⟨plain,off,small⟩ := of_decide_eq_true state
    have front : Consumption.take p true s = some [] := by
      cases h : Consumption.take p true s with
      | none => rw [h] at ok;cases ok
      | some q => cases q with
        | nil => rfl
        | cons => rw [h] at ok;cases ok
    have zone : Consumes (compile false (suffix c.captures)) false (zoneName name) [] := by
      cases name with
      | none => exact absent _
      | some t => exact included _ tidy.1 tidy.2
    have yes : (c.attempt 0 (s ++ zoneName name)).isSome = true := by
      rw [Code.attempt,shaped pat,plain]
      exact hit front zone
    refine ⟨plain,off,small,?_⟩
    intro n
    have zero : c.start n = 0 := by rw [Code.start,off];rfl
    rw [Code.seek,zero]
    change ∃ a, (if 0 ≤ (s ++ zoneName name).length then
      scan c 0 ((s ++ zoneName name).drop 0) else none) = some a
    rw [ite_eq_left (Nat.zero_le _),List.drop_zero]
    cases result : c.attempt 0 (s ++ zoneName name) with
    | none => rw [result] at yes;cases yes
    | some x => exact ⟨_,scan_iff.mpr (.found result)⟩

theorem spelling {c m f name} (localTime : localClock m = true) (ok : supports c (spell f none m) = true)
    (tidy : Name name) : Accepted c (spell f name m) := by
  rw [split localTime]
  exact selected ok tidy

end JsProof.Objects.Dates.ZonePattern
