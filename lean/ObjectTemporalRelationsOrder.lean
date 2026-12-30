import ObjectTemporalStringSeriesPoint

/-!
Compare ISO fields in specification order. The first different
component fixes the sign. A comparison between lists of different
lengths with a shared prefix is outside the represented operations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Relations
open Values (Number Text)

def compareFields : List Int → List Int → Option Int
  | [],[] => some 0
  | x::xs,y::ys => if x > y then some 1 else if x < y then some (-1) else compareFields xs ys
  | _,_ => none

inductive Compared : List Int → List Int → Int → Prop
  | done : Compared [] [] 0
  | greater {x y xs ys} : x > y → Compared (x::xs) (y::ys) 1
  | less {x y xs ys} : x < y → Compared (x::xs) (y::ys) (-1)
  | next {x xs ys n} : Compared xs ys n → Compared (x::xs) (x::ys) n

variable {xs ys : List Int} {n : Int}

theorem compared (ok : compareFields xs ys = some n) : Compared xs ys n := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> cases ok
    exact .done
  | cons x xs ih =>
    cases ys with
    | nil => cases ok
    | cons y ys =>
      rw [compareFields] at ok
      split at ok
      · rename_i gt
        cases ok
        exact .greater gt
      split at ok
      · rename_i lt
        cases ok
        exact .less lt
      rename_i ng nl
      have xy := Int.le_antisymm (Int.le_of_not_gt ng) (Int.le_of_not_gt nl)
      subst y
      exact .next (ih ok)

theorem Compared.result (h : Compared xs ys n) : compareFields xs ys = some n := by
  induction h with
  | done => rfl
  | greater gt => rw [compareFields,ite_eq_left gt]
  | less lt =>
    rw [compareFields,ite_eq_right (Int.not_lt_of_ge (Int.le_of_lt lt)),ite_eq_left lt]
  | next _ ih =>
    rw [compareFields,ite_eq_right (Int.lt_irrefl _),ite_eq_right (Int.lt_irrefl _),ih]

theorem Compared.range (h : Compared xs ys n) : n = -1 ∨ n = 0 ∨ n = 1 := by
  induction h with
  | done => exact .inr (.inl rfl)
  | greater => exact .inr (.inr rfl)
  | less => exact .inl rfl
  | next _ ih => exact ih

theorem Compared.reverse (h : Compared xs ys n) : Compared ys xs (-n) := by
  induction h with
  | done => exact .done
  | greater lt => exact .less lt
  | less lt => exact .greater lt
  | next _ ih => exact .next ih

theorem Compared.zero (h : Compared xs ys n) : n = 0 ↔ xs = ys := by
  induction h with
  | done => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | greater gt => exact ⟨fun eq => (by cases eq),fun eq =>
      (Int.ne_of_gt gt (List.cons.inj eq).1).elim⟩
  | less lt => exact ⟨fun eq => (by cases eq),fun eq =>
      (Int.ne_of_lt lt (List.cons.inj eq).1).elim⟩
  | next _ ih =>
    exact ⟨fun h => congrArg (_ :: ·) (ih.mp h),fun h => ih.mpr (List.cons.inj h).2⟩

theorem reversed (ok : compareFields xs ys = some n) : compareFields ys xs = some (-n) :=
  (compared ok).reverse.result

theorem zero_iff : compareFields xs ys = some 0 ↔ xs = ys := by
  refine ⟨fun ok => (compared ok).zero.mp rfl,?_⟩
  rintro rfl
  apply Compared.result
  induction xs with
  | nil => exact .done
  | cons _ _ ih => exact .next ih

end JsProof.Objects.Temporal.Relations
