import Test262AsiRead

/-!
Normal completion preserves the distinction between an empty value and
JavaScript undefined. The completion of a declaration list is empty
even when one of the initializers produced a value. The anonymous
function in the ReferenceError check owns its own var environment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

inductive Exit where
  | normal
  | jump (again : Bool) (target : Option String)
  | failure (message : Text)
  deriving DecidableEq

structure Completion where
  exit : Exit
  value : Option Datum

def empty : Completion := ⟨.normal,none⟩
def normal (v : Datum) : Completion := ⟨.normal,some v⟩
def undefined := normal .undef

def Completion.fill (c : Completion) (prior : Option Datum) : Completion :=
  ⟨c.exit,c.value.or prior⟩

theorem exit_preserved (c : Completion) (v : Option Datum) :
    (c.fill v).exit = c.exit := rfl

theorem explicit_undefined (v : Option Datum) : undefined.fill v = undefined := rfl

abbrev Action := Eval Completion

def declare : Bindings → Action
  | [],s => some (empty,s)
  | (_,none)::rest,s => declare rest s
  | (x,some e)::rest,s => do
    let (_,t) ← (Expr.write x e).eval s
    declare rest t

def Initial.eval : Initial → Action
  | .empty,s => some (Asi.empty,s)
  | .expr e,s => do
    let (x,t) ← e.eval s
    return (normal x,t)
  | .vars xs,s => declare xs s

def append (first second : Action) : Action := fun s => do
  let (a,t) ← first s
  if a.exit ≠ .normal then return (a,t)
  let (b,u) ← second t
  return (b.fill a.value,u)

theorem stopped {first : Action} {s a t} (ok : first s = some (a,t)) (stop : a.exit ≠ .normal)
    (second : Action) : append first second s = some (a,t) := by
  rw [append,ok]
  dsimp only [bind,Option.bind]
  rw [ite_eq_left stop]; rfl

theorem kept {first second : Action} {s t u v} (one : first s = some (normal v,t))
    (two : second t = some (empty,u)) : append first second s = some (normal v,u) := by
  rw [append,one]
  change (do
    let (next,out) ← second t
    pure (next.fill (normal v).value,out) : Option (Completion × Scope)) = _
  rw [two]
  rfl

def choose (cond : Expr) (yes no : Action) : Action := fun s => do
  let (p,t) ← cond.eval s
  let (c,u) ← (if p.truth then yes else no) t
  return (c.fill (some .undef),u)

def same (e expected : Expr) : Action := fun s => do
  let (x,t) ← e.eval s
  let (y,u) ← expected.eval t
  if Harness.same x y then return (undefined,u)
  return (⟨.failure [],none⟩,u)

def missing (declared name : String) : Action := fun s =>
  if (get name ((declared,.undef)::s)).isNone then some (undefined,s)
  else some (⟨.failure [],none⟩,s)

theorem reference_error {x y s t} (ok : missing x y s = some (undefined,t)) :
    x ≠ y ∧ get y s = none ∧ t = s := by
  rw [missing,get] at ok
  by_cases e : y = x
  · subst y; simp [undefined,normal] at ok
  · rw [ite_eq_right e] at ok
    cases step : get y s with
    | none => rw [step] at ok; cases ok; exact ⟨Ne.symm e,rfl,rfl⟩
    | some v => rw [step] at ok; cases ok

theorem check_same {e expected s x a y b c t}
    (left : Expr.eval e s = some (x,a)) (right : Expr.eval expected a = some (y,b))
    (ok : same e expected s = some (c,t)) (passed : c.exit = .normal) :
    x = y ∧ t = b := by
  simp only [same,left,right,bind,Option.bind] at ok
  split at ok
  · next yes => cases ok; exact ⟨(Harness.same_iff x y).mp yes,rfl⟩
  · cases ok; cases passed

end JsProof.Test262.Asi
