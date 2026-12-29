import Test262AsiCallGrowth

/-!
Instantiate every global binding and function before executing
the first statement. Globals remain visible to closures at call time.
A successful conditional check must skip its throw. The empty value of
a declaration preserves any previous completion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Call
open GeneratorMeta (V num key)
open BinaryScript (World)
open JsProof.Objects (ObjectId)

def names : Line → List String
  | .define x _ => [x]
  | .vars xs _ => xs.map Prod.fst
  | _ => []

def hoist (s : Memory) (line : Line) : Option Memory := do
  let .define x f := line | return s
  let .lambda _ _ _ _ _ _ := f | none
  let (v,t) ← eval 1 f [] s
  return put t x v

def init (p : Script) : Option Memory :=
  let globals := (p.flatMap names).foldl (fun s x => put s x .undef) ({} : Memory)
  p.foldlM hoist globals

def assign (x : String) (e : Term) (s : Memory) : Result := do
  guard (read s [] x).isSome
  let (v,t) ← eval 24 e [] s
  return (v,put t x v)

def declare : List (String × Term) → Memory → Option Memory
  | [],s => some s
  | (x,e)::xs,s => do
    let (_,t) ← assign x e s
    declare xs t

inductive Declares : List (String × Term) → Memory → Memory → Prop where
  | nil : Declares [] s s
  | cons : (read s [] x).isSome = true → Evaluates e [] s (v,t) →
      Declares xs (put t x v) u → Declares ((x,e)::xs) s u

theorem assignment (ok : assign x e s = some (v,t)) : (read s [] x).isSome = true ∧
    ∃ u, Evaluates e [] s (v,u) ∧ t = put u x v := by
  unfold assign at ok
  cases bound : (read s [] x).isSome with
  | false => rw [bound] at ok; cases ok
  | true =>
    rw [bound] at ok
    cases run : eval 24 e [] s with
    | none => rw [run] at ok; cases ok
    | some p =>
      obtain ⟨b,u⟩ := p
      rw [run] at ok
      cases ok
      exact ⟨rfl,u,⟨24,run⟩,rfl⟩

theorem declared (ok : declare xs s = some u) : Declares xs s u := by
  induction xs generalizing s with
  | nil => cases ok; exact .nil
  | cons pair xs ih =>
    obtain ⟨x,e⟩ := pair
    rw [declare] at ok
    cases one : assign x e s with
    | none => rw [one] at ok; cases ok
    | some p =>
      obtain ⟨v,t⟩ := p
      obtain ⟨bound,r,value,rfl⟩ := assignment one
      rw [one] at ok
      exact .cons bound value (ih ok)

inductive Executes : Line → Memory → Option V → Memory → Prop where
  | defined : Executes (.define x f) s none s
  | bound : Declares xs s u → Executes (.vars xs r) s none u
  | wrote : (read s [] x).isSome = true → Evaluates e [] s (v,t) →
      Executes (.assign x e r) s (some v) (put t x v)
  | value : Evaluates e [] s (v,t) → Executes (.expr e r) s (some v) t
  | checked : Evaluates left [] s (a,t) → Evaluates right [] t (b,u) →
      ObjectBox.strict a b = true →
      Executes (.compare left right msg r) s (some .undef) u

abbrev Outcome := Option V × Memory

def execute : Line → Memory → Option Outcome
  | .define _ _,s => some (none,s)
  | .vars xs _,s => do return (none,← declare xs s)
  | .assign x e _,s => do
    let (v,t) ← assign x e s
    return (some v,t)
  | .expr e _,s => do
    let (v,t) ← eval 24 e [] s
    return (some v,t)
  | .compare a b _ _,s => do
    let (x,t) ← eval 24 a [] s
    let (y,u) ← eval 24 b [] t
    guard (ObjectBox.strict x y)
    return (some .undef,u)

theorem executed (ok : execute line s = some (v,t)) : Executes line s v t := by
  cases line with
  | define => cases ok; exact .defined
  | vars xs =>
    rw [execute] at ok
    cases a : declare xs s <;> rw [a] at ok <;> cases ok
    exact .bound (declared a)
  | assign x e =>
    rw [execute] at ok
    cases a : assign x e s with
    | none => rw [a] at ok; cases ok
    | some pair =>
      obtain ⟨b,u⟩ := pair
      rw [a] at ok
      cases ok
      obtain ⟨bound,w,value,rfl⟩ := assignment a
      exact .wrote bound value
  | expr e =>
    rw [execute] at ok
    cases a : eval 24 e [] s with
    | none => rw [a] at ok; cases ok
    | some pair =>
      obtain ⟨b,u⟩ := pair
      rw [a] at ok
      cases ok
      exact .value ⟨24,a⟩
  | compare left right =>
    rw [execute] at ok
    cases a : eval 24 left [] s with
    | none => rw [a] at ok; cases ok
    | some pair =>
      obtain ⟨x,u⟩ := pair
      simp only [a,Option.bind_eq_bind,Option.bind] at ok
      cases b : eval 24 right [] u with
      | none => rw [b] at ok; cases ok
      | some pair =>
        obtain ⟨y,w⟩ := pair
        simp only [b] at ok
        cases eq : ObjectBox.strict x y <;> rw [eq] at ok <;> cases ok
        exact .checked ⟨24,a⟩ ⟨24,b⟩ eq

def run : Script → Outcome → Option Outcome
  | [],s => some s
  | l::ls,(old,s) => do
    let (v,t) ← execute l s
    run ls (v.orElse (fun _ => old),t)

inductive Runs : Script → Outcome → Outcome → Prop where
  | nil : Runs [] s s
  | cons : Executes l s v t → Runs ls (v.orElse (fun _ => old),t) result →
      Runs (l::ls) (old,s) result

theorem sound (ok : run ls start = some result) : Runs ls start result := by
  induction ls generalizing start with
  | nil => cases ok; exact .nil
  | cons l ls ih =>
    obtain ⟨old,s⟩ := start
    rw [run] at ok
    cases h : execute l s with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨v,t⟩ := pair
      rw [h] at ok
      exact .cons (executed h) (ih ok)

end Call

end JsProof.Test262.Asi
