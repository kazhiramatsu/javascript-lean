import FlowLinear

/-!
A list of pure observations runs left to right in the current store.
The VM can reach an arbitrary suffix after a successful prefix. A failed
observation stops the trace before any later actions, including writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Flow.Linear

variable {W A : Type}

def observe : List (W → Bool) → Code W A → Code W A
  | [], next => next
  | p :: ps, next => .read fun w => insist (p w) (observe ps next)

theorem observe_eq (ps : List (W → Bool)) (next : Code W A) (w : W) :
    effect (observe ps next) w = if ps.all (· w) then effect next w else none := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [observe,effect,List.all_cons]
    cases p w with
    | false => rfl
    | true => exact ih

theorem observe_iff {ps : List (W → Bool)} {next : Code W A} {w t : W} {a : A} :
    Runs machine (observe ps next) w a t ↔ ps.all (· w) = true ∧ Runs machine next w a t := by
  rw [runs_iff,observe_eq,runs_iff]
  cases ps.all (· w) with
  | false => exact ⟨(fun h => by cases h),fun h => by cases h.1⟩
  | true => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

theorem observe_prefix {ps : List (W → Bool)} {w : W}
    (ok : ps.all (· w) = true) (qs : List (W → Bool)) (next : Code W A) :
    VM.Trace expansion (VM.start (observe (ps ++ qs) next) w)
      (VM.start (observe qs next) w) := by
  induction ps with
  | nil => exact .refl
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.cons_append,observe]
    refine .next (d := VM.start (insist (p w) (observe (ps ++ qs) next)) w) rfl ?_
    rw [ok.1]
    exact ih ok.2

theorem observe_failure {ps : List (W → Bool)} {p : W → Bool} {w : W}
    (ok : ps.all (· w) = true) (failed : p w = false) (qs : List (W → Bool)) (next : Code W A) :
    VM.Trace expansion (VM.start (observe (ps ++ p :: qs) next) w)
      (VM.start (.blocked "failed check") w) := by
  apply (observe_prefix ok _ next).trans
  rw [observe]
  refine .next (d := VM.start (insist (p w) (observe qs next)) w) rfl ?_
  rw [failed]
  exact .refl

end JsProof.Flow.Linear
