import Test262JSONMethodObserve

/-! Local declarations and method installations. Assignment uses
ordinary Set and never treats an unsupported write as success. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONStringMethods
open Objects
open GeneratorMeta (V)
open JSONMethodBody (CallableExpr Code)
open JSONMethodState (State Info initial asPlain expression setMethod getter install)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)

def localBinding (s : State) (name : String) := JSONStringRealm.localValue (asPlain s) name

def bind (s : State) (name : String) (v : V) : State :=
  let bindings := (name,v)::s.extra.facts.locals
  { s with extra := { s.extra with facts := { s.extra.facts with locals := bindings } } }

inductive Statement where
  | declare (name : String) (expr : CallableExpr)
  | override (name : String) (k : Key) (code : Code)
  | test (args : Args) (want : Want)
  deriving Repr, Lean.ToExpr

abbrev Program := List Statement

def step (s : State) : Statement → Option State
  | .declare name expr => do
    guard ((localBinding s name).isNone)
    let (v,t) ← expression s expr
    return bind t name v
  | .override name k code => do
    let .object i ← localBinding s name | none
    setMethod s i k code
  | .test args want => observe s args want

inductive Step (s : State) : Statement → State → Prop where
  | declare : localBinding s name = none → expression s expr = some (v,t) →
      Step s (.declare name expr) (bind t name v)
  | override : localBinding s name = some (.object i) →
      install s code = (f,t) →
      Set getter t i k (.object f) (.object i) t.nodes.length (.normal true,u) →
      Step s (.override name k code) u
  | test : Observed s args want t → Step s (.test args want) t

theorem stepped {s x u} (ok : step s x = some u) : Step s x u := by
  cases x with
  | declare name expr =>
    rw [step] at ok
    obtain ⟨_,fresh,ok⟩ := bind_some_iff.mp ok
    obtain ⟨⟨v,t⟩,evaluated,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .declare (Option.isNone_iff_eq_none.mp (acceptedGuard fresh)) evaluated
  | test => exact .test (observed ok)
  | override name k code =>
    rw [step] at ok
    obtain ⟨v,found,ok⟩ := bind_some_iff.mp ok
    cases v with
    | symbol | primitive => cases ok
    | object i =>
      have write := JSONMethodState.written ok
      cases step : install s code with
      | mk f t =>
        rw [step] at write
        exact .override found step write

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

end JsProof.Test262.JSONStringMethods
