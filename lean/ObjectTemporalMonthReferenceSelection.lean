import ObjectTemporalMonthReferenceChoice

/-!
A successful scan returns an actual occurrence that dominates every
other eligible date. An empty result rules out every occurrence in
the inspected periods. Two optimal ISO days must be identical.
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

variable {p : Period} {c : Code} {d m : Nat} {day : Int}
variable {xs : List Period} {s : Civil.System}

def Candidate (xs : List Period) (c : Code) (d : Nat) (day : Int) :=
  ∃ p ∈ xs, Occurs p c d day

def Best (xs : List Period) (c : Code) (d : Nat) (day : Int) :=
  Candidate xs c d day ∧ ∀ b, Candidate xs c d b → Preferred day b

theorem bestUnique {other : Int} (a : Best xs c d day) (b : Best xs c d other) : day = other :=
  unique (a.2 _ b.1) (b.2 _ a.1)

theorem split : Candidate (p::xs) c d day ↔
    p.atCode c d = some day ∨ Candidate xs c d day := by
  constructor
  · rintro ⟨q,mem,h⟩
    cases mem with
    | head => exact .inl (occurrence.mpr h)
    | tail _ later => exact .inr ⟨q,later,h⟩
  · rintro (h|⟨q,mem,h⟩)
    · exact ⟨p,.head _,occurrence.mp h⟩
    · exact ⟨q,.tail _ mem,h⟩

def Decision (xs : List Period) (c : Code) (d : Nat) : Option Int → Prop
  | none => ∀ b, ¬ Candidate xs c d b
  | some a => Best xs c d a

theorem decideAll (xs : List Period) (c : Code) (d : Nat) :
    Decision xs c d (select c d xs) := by
  induction xs with
  | nil =>
    intro b h
    obtain ⟨_,mem,_⟩ := h
    cases mem
  | cons p xs ih =>
    rw [select]
    cases tail : select c d xs with
    | none =>
      rw [tail] at ih
      cases head : p.atCode c d with
      | none =>
        intro b h
        rcases split.mp h with eq | later
        · rw [head] at eq; cases eq
        · exact ih b later
      | some a =>
        refine ⟨split.mpr (.inl head),fun b h => ?_⟩
        rcases split.mp h with eq | later
        · rw [head] at eq; cases eq; exact reflexive _
        · exact False.elim (ih b later)
    | some t =>
      rw [tail] at ih
      have later : Best xs c d t := ih
      have member := (split (p:=p)).mpr (.inr later.1)
      cases head : p.atCode c d with
      | none =>
        refine ⟨member,fun b h => ?_⟩
        rcases split.mp h with eq | h
        · rw [head] at eq; cases eq
        · exact later.2 b h
      | some a =>
        rw [choose]
        by_cases better : Preferred a t
        · rw [ite_eq_left better]
          refine ⟨split.mpr (.inl head),fun b h => ?_⟩
          rcases split.mp h with eq | h
          · rw [head] at eq; cases eq; exact reflexive _
          · exact trans better (later.2 b h)
        · rw [ite_eq_right better]
          refine ⟨member,fun b h => ?_⟩
          rcases split.mp h with eq | h
          · rw [head] at eq; cases eq; exact (total a t).resolve_left better
          · exact later.2 b h

theorem selected (hit : select c d xs = some day) : Best xs c d day := by
  have h := decideAll xs c d
  rw [hit] at h
  exact h

end JsProof.Objects.Temporal.MonthReference
