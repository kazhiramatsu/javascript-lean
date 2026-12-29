import Test262AsiFlow

/-!
ForBodyEvaluation tests before entering. DoWhileLoopEvaluation enters
once without testing. As in JSCert's completion rules, the running value
survives an empty statement and only the intended loop consumes a jump.
The semantics has no iteration bound. The executable check uses fuel and
rejects exhaustion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

inductive Turn where
  | done (result : Completion)
  | more (value : Datum)

def target (label : Option String) : Option String → Bool
  | none => true
  | some x => decide (label = some x)

def proceed (inc : Option Expr) (v : Datum) : Eval Turn := fun s => do
  match inc with
  | none => return (.more v,s)
  | some e =>
    let (_,t) ← e.eval s
    return (.more v,t)

def advance (label : Option String) (inc : Option Expr) (v : Datum)
    (result : Completion) : Eval Turn := fun s => do
  let last := result.value.getD v
  match result.exit with
  | .normal => proceed inc last s
  | .jump again name =>
    if !(target label name) then return (.done (result.fill (some v)),s)
    if again then proceed inc last s else return (.done (normal last),s)
  | .failure _ => return (.done (result.fill (some v)),s)

def test (p : Option Expr) (s : Scope) : Option (Bool × Scope) := do
  match p with
  | none => return (true,s)
  | some e =>
    let (v,t) ← e.eval s
    return (v.truth,t)

structure Loop where
  label : Option String
  condition : Option Expr
  inc : Option Expr
  body : Action

def Loop.turn (l : Loop) (before : Bool) (v : Datum) : Eval Turn := fun s => do
  let (go,t) ← if before then test l.condition s else some (true,s)
  if !go then return (.done (normal v),t)
  let (out,u) ← l.body t
  advance l.label l.inc v out u

def Loop.spin (l : Loop) : Nat → Bool → Datum → Action
  | 0,_,_,_ => none
  | n+1,b,v,s => do
    let (step,t) ← l.turn b v s
    match step with
    | .done r => return (r,t)
    | .more w => l.spin n true w t

inductive Loops (l : Loop) : Bool → Datum → Scope → Completion → Scope → Prop where
  | done : l.turn before value s = some (.done r,t) → Loops l before value s r t
  | more : l.turn before value s = some (.more next,t) →
      Loops l true next t r u → Loops l before value s r u

variable {l : Loop} {before : Bool} {value : Datum} {s t : Scope} {r : Completion}

theorem loop_sound {fuel} (pass : l.spin fuel before value s = some (r,t)) :
    Loops l before value s r t := by
  induction fuel generalizing before value s with
  | zero => cases pass
  | succ n ih =>
    cases step : l.turn before value s with
    | none => rw [Loop.spin,step] at pass; cases pass
    | some pair =>
      obtain ⟨action,u⟩ := pair
      rw [Loop.spin,step] at pass
      cases action with
      | done _ => cases pass; exact .done step
      | more _ => exact .more step (ih pass)

theorem Loops.enough (run : Loops l before value s r t) :
    ∃ bound, ∀ fuel, bound ≤ fuel → l.spin fuel before value s = some (r,t) := by
  induction run with
  | done step =>
    refine ⟨1,?_⟩
    intro fuel lower
    cases fuel with
    | zero => cases lower
    | succ n => rw [Loop.spin,step]; rfl
  | more step _ ih =>
    obtain ⟨k,all⟩ := ih
    refine ⟨k+1,?_⟩
    intro fuel lower
    cases fuel with
    | zero => cases lower
    | succ n => rw [Loop.spin,step]; exact all n (Nat.le_of_succ_le_succ lower)

theorem Loops.unique {c u} (x : Loops l before value s r t)
    (y : Loops l before value s c u) : r = c ∧ t = u := by
  obtain ⟨m,a⟩ := x.enough
  obtain ⟨n,b⟩ := y.enough
  exact Prod.mk.inj (Option.some.inj
    ((a _ (Nat.le_max_left m n)).symm.trans (b _ (Nat.le_max_right m n))))

theorem break_skips (label inc v body s) :
    advance label inc v ⟨.jump false none,body⟩ s = some (.done (normal (body.getD v)),s) := rfl

theorem propagate {x label} (notHere : label ≠ some x) (again inc v s) :
    advance label inc v ⟨.jump again (some x),none⟩ s =
      some (.done ⟨.jump again (some x),some v⟩,s) := by
  simp [advance,target,notHere,Completion.fill]

end JsProof.Test262.Asi
