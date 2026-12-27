import Test262ClassBindingsSyntax

/-!
A single class activation. The outer binding is mutable. The lexical
class name is an immutable binding allocated before heritage evaluation
and initialized only after method definition. Closure records store the
captured environment, independent of their call receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

inductive Scope where
  | outside | inside
  deriving Repr, DecidableEq

structure Closure where
  scope : Scope
  action : Probe
  deriving Repr

inductive V where
  | scalar (v : Datum)
  | constructor
  | errorObject
  | parent (key : String) (value : Datum)
  | closure (f : Closure)
  deriving Repr

abbrev Entries := List (String × V)

structure State where
  globals : Entries := []
  inner : Option String := none
  ready : Bool := false
  methods : List (String × Closure) := []
  inherited : Option (String × Datum) := none
  fields : Entries := []
  secrets : List (String × Datum) := []
  deriving Repr

def State.outside (s : State) (x : String) : Option V :=
  Defaults.lookup x s.globals

def State.put (s : State) (x : String) (v : V) : State :=
  {s with globals := (x,v) :: s.globals}

def State.bind (s : State) (x : String) (v : V) : Option State := do
  let _ ← s.outside x
  return s.put x v

def State.fresh (s : State) (className : Option String) : State :=
  {s with inner := className,ready := false}

def State.initialize (s : State) : State := {s with ready := true}

def State.captured (s : State) (region : Scope) (x : String) : Bool :=
  match region,s.inner with
  | .inside,some y => decide (x = y)
  | _,_ => false

inductive Answer where
  | value (v : V)
  | referenceError
  | typeError
  deriving Repr

abbrev Effect := Answer × State

def State.get (s : State) (region : Scope) (x : String) : Option Answer := do
  if s.captured region x then
    return if s.ready then .value .constructor else .referenceError
  return .value (← s.outside x)

def State.set (s : State) (region : Scope) (x : String) (v : V) : Option Effect := do
  if s.captured region x then
    return (if s.ready then .typeError else .referenceError,s)
  let next ← s.bind x v
  return (.value (.scalar .undef),next)

def Closure.invoke (f : Closure) (s : State) : Option Effect := do
  match f.action with
  | .read x => return (← s.get f.scope x,s)
  | .write x v => s.set f.scope x (.scalar v)

theorem State.here (s : State) (x : String) (v : V) :
    (s.put x v).outside x = some v := by
  change Defaults.lookup x ((x,v) :: s.globals) = _
  rw [Defaults.lookup,ite_eq_left rfl]

theorem State.there (s : State) {x y : String} (different : x ≠ y) (v : V) :
    (s.put y v).outside x = s.outside x := by
  change Defaults.lookup x ((y,v) :: s.globals) = _
  rw [Defaults.lookup,ite_eq_right different]; rfl

theorem bound {s x v t} (ok : State.bind s x v = some t) :
    ∃ old, s.outside x = some old ∧ t = s.put x v ∧ t.outside x = some v := by
  rw [State.bind] at ok
  obtain ⟨old,found,done⟩ := Defaults.splitBind ok
  cases done
  exact ⟨old,found,rfl,s.here ..⟩

theorem class_name {s : State} {x : String} (boundName : s.inner = some x) :
    s.captured .inside x = true := by
  unfold State.captured
  rw [boundName]
  exact decide_eq_true rfl

theorem temporal_dead_zone (s : State) (x : String) (v : V) :
    let t := s.fresh (some x)
    t.get .inside x = some .referenceError ∧ t.set .inside x v = some (.referenceError,t) := by
  let t := s.fresh (some x)
  have same : t.captured .inside x = true := class_name rfl
  constructor
  · change t.get _ _ = _
    rw [State.get,same]; rfl
  · change t.set _ _ _ = _
    rw [State.set,same]; rfl

theorem immutable {s : State} {x : String} (named : s.inner = some x) (ready : s.ready = true)
    (v : Datum) :
    (Closure.mk .inside (.read x)).invoke s = some (.value .constructor,s) ∧
    (Closure.mk .inside (.write x v)).invoke s = some (.typeError,s) := by
  constructor
  · change (s.get .inside x >>= fun a => some (a,s)) = _
    rw [State.get,class_name named,ready]; rfl
  · change s.set .inside x (.scalar v) = _
    rw [State.set,class_name named,ready]; rfl

theorem independent {s : State} {x : String} {old : V} (named : s.inner = some x)
    (ready : s.ready = true) (outer : s.outside x = some old) (v : Datum) :
    let t := s.put x (.scalar v)
    (Closure.mk .outside (.write x v)).invoke s = some (.value (.scalar .undef),t) ∧
    (Closure.mk .outside (.read x)).invoke t = some (.value (.scalar v),t) ∧
    (Closure.mk .inside (.read x)).invoke t = some (.value .constructor,t) ∧
    (Closure.mk .inside (.write x v)).invoke t = some (.typeError,t) := by
  let t := s.put x (.scalar v)
  refine ⟨?_,?_,immutable (s := t) named ready v⟩
  · change s.set .outside x (.scalar v) = _
    rw [State.set,State.bind,outer]; rfl
  · change (t.get .outside x >>= fun a => some (a,t)) = _
    have here : t.outside x = some (.scalar v) := s.here ..
    rw [State.get,here]; rfl
end JsProof.Test262.ClassBindings
