import Test262JSONStringCall
import Test262JSONForwardWrite

/-! Sequence of immutable local names, ordinary writes through those
names, and complete observations. Reusing a value across calls
preserves its identity. No declarations are silently ignored. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringify
open Objects
open JSONStringRealm (State initial localValue wrapped callable)
open JSONStringValue (Term evaluate)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

inductive Property where
  | field (key : Key)
  | symbol (name : String)
  deriving Repr, Lean.ToExpr

def Property.key (s : State) : Property → Option Key
  | .field k => some k
  | .symbol name => do
    let .symbol id ← localValue s name | none
    return .symbol id

def declare (s : State) (name : String) (expr : Term) : Option State := do
  guard ((localValue s name).isNone)
  let (v,t) ← evaluate s expr
  return {t with extra := { t.extra with locals := (name,v)::t.extra.locals }}

def write (s : State) (name : String) (access : Property) (expr : Term) : Option State := do
  let .object i ← localValue s name | none
  guard (!callable s i && (wrapped s i).isNone)
  let k ← access.key s
  let (v,t) ← evaluate s expr
  JSONForwardWrite.store t i k v

inductive Statement where
  | bind (name : String) (expr : Term)
  | update (name : String) (access : Property) (expr : Term)
  | test (a : Args) (expected : Want)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (s : State) : Statement → Option State
  | .bind name expr => declare s name expr
  | .update name access expr => write s name access expr
  | .test a want => observe s a want

inductive Step (s : State) : Statement → State → Prop where
  | bind : localValue s name = none → evaluate s expr = some (v,t) →
      Step s (.bind name expr) { t with extra := { t.extra with locals := (name,v)::t.extra.locals }}
  | update {access : Property} : localValue s name = some (.object i) → callable s i = false → wrapped s i = none →
      access.key s = some k → evaluate s expr = some (v,t) →
      JSONForwardWrite.store t i k v = some u → Step s (.update name access expr) u
  | test : Observed s a want t → Step s (.test a want) t

theorem stepped {s x u} (ok : step s x = some u) : Step s x u := by
  cases x with
  | bind name expr =>
    rw [step,declare] at ok
    obtain ⟨_,fresh,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨v,t⟩,evaluated,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .bind (Option.isNone_iff_eq_none.mp (acceptedGuard fresh)) evaluated
  | test a want => exact .test (observed ok)
  | update name access expr =>
    rw [step,write] at ok
    obtain ⟨target,found,ok⟩ := bind_some_iff.mp ok
    cases target with
    | symbol | primitive => cases ok
    | object i =>
      obtain ⟨_,plain,ok⟩ := bind_some_iff.mp ok
      obtain ⟨key,atKey,ok⟩ := bind_some_iff.mp ok
      obtain ⟨⟨v,t⟩,value,ok⟩ := bind_some_iff.mp ok
      obtain ⟨fn,box⟩ := Bool.and_eq_true_iff.mp (acceptedGuard plain)
      exact .update found (by cases eq : callable s i <;> first | rfl | rw [eq] at fn; cases fn) (Option.isNone_iff_eq_none.mp box)
        atKey value ok

inductive Sequence : State → Program → State → Prop where
  | nil : Sequence s [] s
  | cons : Step s x t → Sequence t xs u → Sequence s (x::xs) u

def run : State → Program → Option State
  | s,[] => some s
  | s,x::xs => (step s x).bind (fun t => run t xs)

theorem executed {s p t} (ok : run s p = some t) : Sequence s p t := by
  induction p generalizing s with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    obtain ⟨u,first,ok⟩ := bind_some_iff.mp ok
    exact .cons (stepped first) (ih ok)

def check (p : Program) := (run initial p).isSome
def Verified (p : Program) := ∃ t, Sequence initial p t

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases ran : run initial p with
  | none => rw [ran] at ok; cases ok
  | some t => exact ⟨t,executed ran⟩

end JsProof.Test262.JSONStringify
