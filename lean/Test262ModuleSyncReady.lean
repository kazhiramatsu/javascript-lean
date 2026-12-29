import Test262ModuleDeferred
import Test262ModuleLink

/-!
ReadyForSyncExecution traverses all requested modules *before* running
the first body. A repeated module in this search is harmless. A module
already evaluating on the outside stack is different. An evaluated
member whose component root is still awaiting settlement must also wait.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ModuleSync
open Modules (Table)

inductive Phase where
  | linked (hasTLA : Bool)
  | evaluating
  | asynchronous
  | evaluated (rootComplete : Bool)
  deriving Repr, DecidableEq

structure Inputs where
  db : Table
  phase : String → Phase

inductive Decision where
  | skip
  | block
  | inspect (children : List String)
  deriving Repr, DecidableEq

def inspect (g : Inputs) (seen : List String) (name : String) : Option Decision :=
  if seen.contains name then some .skip
  else match g.phase name with
    | .evaluated true => some .skip
    | .linked false => do return .inspect (Modules.requests (← Modules.fetch g.db name))
    | _ => some .block

def search (g : Inputs) : Nat → List String → List String → Option Bool
  | 0,_,_ => none
  | _+1,_,[] => some true
  | n+1,seen,x::xs =>
    match inspect g seen x with
    | none => none
    | some .skip => search g n seen xs
    | some .block => some false
    | some (.inspect deps) => search g n (x::seen) (deps ++ xs)

inductive Checks (g : Inputs) : List String → List String → Bool → Prop where
  | done : Checks g seen [] true
  | skip : inspect g seen x = some .skip → Checks g seen xs answer →
      Checks g seen (x::xs) answer
  | blocked : inspect g seen x = some .block → Checks g seen (x::xs) false
  | visit : inspect g seen x = some (.inspect deps) → Checks g (x::seen) (deps ++ xs) answer →
      Checks g seen (x::xs) answer

theorem searched {g fuel seen todo answer} (ok : search g fuel seen todo = some answer) :
    Checks g seen todo answer := by
  induction fuel generalizing seen todo with
  | zero => cases ok
  | succ n ih =>
    cases todo with
    | nil => cases ok; exact .done
    | cons x xs =>
      rw [search] at ok
      cases h : inspect g seen x with
      | none => rw [h] at ok; contradiction
      | some d =>
        rw [h] at ok
        cases d with
        | block => cases ok; exact .blocked h
        | skip => exact .skip h (ih ok)
        | inspect _ => exact .visit h (ih ok)

theorem Checks.unique {g seen todo a b} (ha : Checks g seen todo a)
    (hb : Checks g seen todo b) : a = b := by
  induction ha with
  | done => cases hb; rfl
  | blocked h =>
    cases hb with
    | blocked => rfl
    | skip s _ | visit s _ => rw [h] at s; cases s
  | skip h _ ih =>
    cases hb with
    | blocked s | visit s _ => rw [h] at s; cases s
    | skip _ tail => exact ih tail
  | visit h _ ih =>
    cases hb with
    | blocked s | skip s _ => rw [h] at s; cases s
    | visit s tail => rw [h] at s; cases s; exact ih tail

def ready (g : Inputs) (name : String) := search g (Modules.loadBudget g.db) [] [name]

/-- An unsafe read throws before calling the evaluator. A missing
    record or an exhausted search cannot produce an exception witness. -/
def demand {σ α : Type} (g : Inputs) (name : String) (f : σ → Except Runtime.Error α × σ)
    (s : σ) : Option (Except Runtime.Error α × σ) := do
  if ← ready g name then return f s
  return (.error .typeError,s)

theorem untouched {g name} (no : ready g name = some false)
    (f : σ → Except Runtime.Error α × σ) (s : σ) :
    demand g name f s = some (.error .typeError,s) := by
  unfold demand
  rw [no]
  rfl

theorem refused {g name} (no : ready g name = some false) :
    Checks g [] [name] false ∧ ¬ Checks g [] [name] true := by
  have h := searched no
  exact ⟨h,fun yes => by cases h.unique yes⟩

theorem running {g : Inputs} {name} (outside : g.phase name = .evaluating) :
    Checks g [] [name] false := by
  refine .blocked ?_
  unfold inspect
  rw [outside]
  rfl

theorem pending_component {g : Inputs} {name} (waiting : g.phase name = .evaluated false) :
    Checks g [] [name] false := by
  refine .blocked ?_
  unfold inspect
  rw [waiting]
  rfl

theorem settled {g : Inputs} {name} (complete : g.phase name = .evaluated true) :
    Checks g [] [name] true := by
  refine .skip ?_ .done
  unfold inspect
  rw [complete]
  rfl

theorem enough (db : Table) : 2 ≤ Modules.loadBudget db := by
  induction db with
  | nil => exact Nat.le_refl _
  | cons item xs ih =>
    rcases item with ⟨x,source⟩
    cases source with
    | invalid _ => exact ih
    | valid _ => exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem reuse {g : Inputs} {x} (completed : g.phase x = .evaluated true) :
    ready g x = some true := by
  have skip : inspect g [] x = some .skip := by unfold inspect; rw [completed]; rfl
  unfold ready
  have n := enough g.db
  generalize Modules.loadBudget g.db = k at *
  cases k with
  | zero => cases n
  | succ k =>
    cases k with
    | zero => exact False.elim ((by decide : ¬ 2 ≤ 1) n)
    | succ _ => rw [search,skip]; rfl

end JsProof.Test262.ModuleSync
