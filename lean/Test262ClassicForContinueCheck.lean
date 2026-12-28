import Test262ClassicForContinueControl
import Test262Assert

/-!
Each assertion maps the already stored callbacks and checks every resulting primitive value in order. The next experiment starts from a fresh probes array and a new loop-local environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForContinue
open JsProof.Values (Datum)
open ClassicFor (Execution)
open GeneratorMeta (unpack)

def compare : List Datum → List Datum → Bool
  | [],[] => true
  | x::xs,y::ys => Harness.same x y && compare xs ys
  | _,_ => false

theorem compared {xs ys} : compare xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons => constructor <;> intro eq <;> cases eq
  | cons a as ih =>
    cases ys with
    | nil => constructor <;> intro eq <;> cases eq
    | cons b bs =>
      rw [compare,Bool.and_eq_true,Harness.same_iff,ih]
      exact ⟨fun ⟨x,y⟩ => by cases x;cases y;rfl,fun h => by cases h;exact ⟨rfl,rfl⟩⟩

structure Trial where
  mode : Mode
  limit : Nat
  expected : List Datum
  deriving Lean.ToExpr

def checkTrial (q : Trial) : Bool :=
  let s := (outcome q.mode q.limit).state
  (mapping s).any (fun actual => compare actual q.expected)

def Nested (mode : Mode) : Prop :=
  match mode with
  | .nested n => ∀ s, ∃ k r, k ≤ n+1 ∧ Execution (inner n).loop [] k s r ∧
      r.statement = nested n s
  | _ => True

structure Verified (q : Trial) : Prop where
  execution : Execution (outer q.mode q.limit).loop (labels q.mode) (q.limit+1) {}
    (outcome q.mode q.limit)
  inner : Nested q.mode
  stopped : (outcome q.mode q.limit).phase = .test
  reached : (outcome q.mode q.limit).state.i.value = q.limit
  observed : let s := (outcome q.mode q.limit).state
             Mapped s s.callbacks q.expected

theorem check_trial_iff {q} : checkTrial q = true ↔ Verified q := by
  have nestedOk : Nested q.mode := by
    cases q.mode with
    | nested n => exact nested_execution n
    | _ => trivial
  have ran := executed q.mode q.limit
  unfold checkTrial mapping
  dsimp only
  constructor
  · intro ok
    refine ⟨ran.1,nestedOk,ran.2.1,ran.2.2,invoked.mp ?_⟩
    cases hit : invokeAll (outcome q.mode q.limit).state (outcome q.mode q.limit).state.callbacks with
    | none => rw [hit] at ok;cases ok
    | some xs =>
      rw [hit] at ok
      exact congrArg some (compared.mp ok)
  · intro ok
    rw [invoked.mpr ok.observed]
    exact compared.mpr rfl

abbrev Program := List Trial

def check (p : Program) := !p.isEmpty && p.all checkTrial

def Observed (p : Program) := p ≠ [] ∧ ∀ q ∈ p, Verified q

theorem check_iff {p} : check p = true ↔ Observed p := by
  rw [check,Bool.and_eq_true,Values.checked_all]
  constructor
  · rintro ⟨ne,ok⟩
    exact ⟨(fun h => by rw [h] at ne;cases ne),fun q member => check_trial_iff.mp (ok q member)⟩
  · rintro ⟨ne,ok⟩
    refine ⟨?_,fun q member => check_trial_iff.mpr (ok q member)⟩
    cases p with
    | nil => exact False.elim (ne rfl)
    | cons => rfl

end JsProof.Test262.ClassicForContinue
