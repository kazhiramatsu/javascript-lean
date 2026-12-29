import Test262MathExactRun

/-! A closed script may initialize or update fresh var bindings. Unbound
reads and writes are rejected. Every admitted script ends in an observed
SameValue check, using canonical NaN and distinct encodings for ±0. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.MathExact
open Values
open Objects.Assign (bind_some_iff)

inductive Statement where
  | set (declare : Bool) (name : String) (expr : Term)
  | expect (actual expected : Term)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (ρ : Env) : Statement → Option Env
  | .set declare name t => do
    if !(declare || (ρ.lookup name).isSome) then none
    else return (name,← eval ρ t) :: ρ
  | .expect a b => do
    let x ← eval ρ a
    let y ← eval ρ b
    if x = y then some ρ else none

inductive Step (ρ : Env) : Statement → Env → Prop where
  | set (declared : declare || (ρ.lookup name).isSome) (ran : Evaluated ρ t v) :
      Step ρ (.set declare name t) ((name,v)::ρ)
  | expect (actual : Evaluated ρ a d) (expected : Evaluated ρ b d) :
      Step ρ (.expect a b) ρ

theorem stepped {ρ st out} (ok : step ρ st = some out) : Step ρ st out := by
  cases st with
  | set declare name t =>
    rw [step] at ok
    cases bound : declare || (ρ.lookup name).isSome with
    | false => rw [bound] at ok; cases ok
    | true =>
      rw [bound] at ok
      obtain ⟨x,read,eq⟩ := bind_some_iff.mp ok
      cases eq
      exact .set bound (evaluated ρ t read)
  | expect a b =>
    rw [step] at ok
    obtain ⟨x,actual,ok⟩ := bind_some_iff.mp ok
    obtain ⟨y,expected,eq⟩ := bind_some_iff.mp ok
    by_cases agree : x = y
    · cases agree
      rw [ite_eq_left rfl] at eq
      cases eq
      exact .expect (evaluated ρ a actual) (evaluated ρ b expected)
    · rw [ite_eq_right agree] at eq; cases eq

def run (ρ : Env) : Program → Bool
  | [] => false
  | [.set ..] => false
  | [.expect a b] => (step ρ (.expect a b)).isSome
  | s :: t :: tail =>
    match step ρ s with
    | none => false
    | some next => run next (t::tail)

inductive Steps : Env → Program → Prop where
  | done (last : Step ρ (.expect a b) ρ) : Steps ρ [.expect a b]
  | more (first : Step ρ s next) (rest : Steps next tail) : Steps ρ (s::tail)

theorem ran (ρ : Env) (p : Program) (ok : run ρ p = true) : Steps ρ p := by
  induction p generalizing ρ with
  | nil => cases ok
  | cons s tail ih =>
    cases tail with
    | nil =>
      cases s with
      | set => cases ok
      | expect a b =>
        rw [run] at ok
        cases last : step ρ (.expect a b) with
        | none => rw [last] at ok; cases ok
        | some out =>
          have done := stepped last
          cases done with
          | expect actual expected => exact .done (.expect actual expected)
    | cons t rest =>
      rw [run] at ok
      cases first : step ρ s with
      | none => rw [first] at ok; cases ok
      | some next => rw [first] at ok; exact .more (stepped first) (ih next ok)

def check (p : Program) := run [] p

def Verified (p : Program) := Steps [] p

theorem verified {p} (ok : check p = true) : Verified p := ran [] p ok

end JsProof.Test262.MathExact
