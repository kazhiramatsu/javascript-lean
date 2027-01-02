import FlowClassRegExpCharacterStep

/-! Run one test over a private suffix cursor. Each successful read
    strictly shortens that suffix, so the input length suffices for
    termination without any assumption on the character class. -/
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

def walk (m : Alphabet) (e : Escape) (anchored : Bool) : Nat → Code Text Bool
  | 0 => .read fun s => .done (anchored && s.isEmpty)
  | fuel + 1 => .read fun s =>
    match take m s with
    | none => .done (anchored && s.isEmpty)
    | some (n,r) =>
      let hit := includes e n
      .write r (if hit = anchored then walk m e anchored fuel else .done hit)

theorem visits (m e mode) {s : Text} {fuel : Nat} (enough : s.length ≤ fuel) :
    ∃ b r, Runs machine (walk m e mode fuel) s b r ∧ (Tests m e mode s ↔ b = true) := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | nil => exact ⟨_,_,.read .done,stopped (by cases m <;> rfl) _⟩
    | cons => exact False.elim (Nat.not_succ_le_zero _ enough)
  | succ k ih =>
    cases hit : take m s with
    | none =>
      refine ⟨mode && s.isEmpty,s,?_,stopped hit _⟩
      rw [walk,Runs.read_iff,hit]
      exact .done
    | some pair =>
      obtain ⟨n,r⟩ := pair
      have next := take_iff.mp hit
      have same := following (e := e) next mode
      by_cases proceed : includes e n = mode
      · rw [ite_eq_left proceed] at same
        obtain ⟨b,t,ran,result⟩ := ih
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (progress next) enough))
        refine ⟨b,t,?_,same.trans result⟩
        rw [walk,Runs.read_iff,hit]
        dsimp only
        rw [ite_eq_left proceed]
        exact .write ran
      rw [ite_eq_right proceed] at same
      refine ⟨_,r,?_,same⟩
      rw [walk,Runs.read_iff,hit]
      dsimp only
      rw [ite_eq_right proceed]
      exact .write .done

def probe (m : Alphabet) (e : Escape) (anchored : Bool) : Code Text Bool :=
  .read fun s =>
    if anchored && s.isEmpty then .done false
    else walk m e anchored s.length

theorem answered (m e mode s) :
    ∃ b r, Runs machine (probe m e mode) s b r ∧
      (Matched m e mode s ↔ b = true) := by
  obtain ⟨b,r,run,seen⟩ := visits m e mode (Nat.le_refl s.length)
  cases mode with
  | false => exact ⟨_,_,.read run,seen⟩
  | true =>
    cases s with
    | nil => exact ⟨false,[],.read .done,⟨fun h => (h.1 rfl).elim,fun h => by cases h⟩⟩
    | cons u tail =>
      exact ⟨_,_,.read run,⟨fun h => seen.mp h.2,
        fun h => ⟨List.cons_ne_nil u tail,seen.mpr h⟩⟩⟩

end JsProof.Flow.EscapeMatcher
