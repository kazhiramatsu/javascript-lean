import Test262ClassReturnSyntax

/-!
Projection of one fresh realm. The two intrinsic prototype objects and
their constructors are observable through getPrototypeOf. Constructor and
prototype links are installed separately for the parent and derived classes.
Counters are bounded by the exact nonnegative integer range.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

def numeric (n : Nat) : JSVal := .primitive (.number (.ofNat n))
def stringValue (s : String) : JSVal := .primitive (.text ((bytes s).map Char.toNat))

inductive Why where
  | absent (name : String)
  | uninitialized
  | readThis
  | repeated
  | invalidBase
  | primitive
  | iterator (error : JSVal)
  | nullThrown
  deriving Repr, DecidableEq

def Why.kind (h : Store) : Why → Option ErrorKind
  | .absent _ | .uninitialized | .readThis | .repeated => some .reference
  | .invalidBase | .primitive => some .typeError
  | .iterator v => if isHarnessError h (.throwValue v) then some .harness else none
  | .nullThrown => none

inductive Event where
  | enter | superCall | base | readThis
  | writeProp (n : Nat)
  | increment (name : String) (n : Nat)
  | field (n : Nat)
  | returns | throwNull | caught | finallyBody
  | iterator | next | close | throwError
  | same (x y : JSVal)
  | throws (expected : ErrorKind) (why : Why)
  deriving Repr, DecidableEq

inductive Cell where
  | value (v : JSVal)
  | counter (n : Nat)
  | error (v : JSVal)
  | iterator (id : ObjectId) (close : Close)
  deriving Repr, DecidableEq

structure Env where
  h : Store
  vars : List (String × Cell) := []

def Env.write (env : Env) (name : String) (cell : Cell) : Env :=
  {env with vars := (name,cell)::env.vars}

def Env.add (env : Env) (g : Global) : Option Env := do
  guard (lookup g.name env.vars).isNone
  match g.initial with
  | .counter => return env.write g.name (.counter 0)
  | .uninitialized => return env.write g.name (.value .undef)
  | .error =>
    let (.throwValue value,h) := throwHarness env.h [] | none
    return ({env with h} : Env).write g.name (.error value)
  | .iterator close =>
    let (id,h) := env.h.allocate {prototype := some 0}
    return ({env with h} : Env).write g.name (.iterator id close)

def Env.initialize (env : Env) : List Global → Option Env
  | [] => some env
  | g::gs => do
    let next ← env.add g
    next.initialize gs

def objectPrototype : ObjectId := 0
def functionPrototype : ObjectId := 1
def objectConstructor : ObjectId := 2
def functionConstructor : ObjectId := 3

def proto (parent : Option ObjectId) (owner : ObjectId) : Object :=
  {prototype := parent,properties := [(constructorKey,.data (.object owner) true false true)]}

def ctor (parent : ObjectId) (instanceProto : ObjectId) : Object :=
  {prototype := some parent,properties := [(prototypeKey,.data (.object instanceProto) false false false)]}

def intrinsic : Env := {h := {extra := {}, nodes := [
  proto none objectConstructor,
  proto (some objectPrototype) functionConstructor,
  ctor functionPrototype objectPrototype,
  ctor functionPrototype functionPrototype]}}

def install (env : Env) (name : Option String) (parent : ObjectId)
    (ancestor : Option ObjectId) : Installed × Env :=
  let start := env.h.nodes.length
  let (owner,one) := env.h.allocate (ctor parent (start+1))
  let (prototype,two) := one.allocate (proto ancestor owner)
  let cls : Installed := ⟨owner,prototype,[]⟩
  let h := match name with
    | some x => {two with extra := {two.extra with classes := (x,cls)::two.extra.classes}}
    | none => two
  (cls,{env with h})

structure State where
  env : Env
  child : Installed
  parent : Option Installed
  self : Option ObjectId := none
  arrow : Option (Stored × ObjectId) := none
  events : List Event := []

def State.note (s : State) (e : Event) : State := {s with events := s.events ++ [e]}

def State.withHeap (s : State) (h : Store) : State := {s with env := {s.env with h}}

def State.variable (s : State) (name : String) : Option Cell := lookup name s.env.vars

def State.write (s : State) (name : String) (cell : Cell) : State :=
  {s with env := s.env.write name cell}

def State.increment (s : State) (name : String) : Option (Nat × State) := do
  let some (.counter n) := s.variable name | none
  guard (n < 9007199254740991)
  let next := s.write name (.counter (n+1))
  return (n+1,next.note (.increment name (n+1)))

def State.compare (s : State) (x y : JSVal) : Option State :=
  if Properties.same x y then some (s.note (.same x y)) else none

def State.expected (s : State) (why : Why) (error : ErrorKind) : Option State :=
  if why.kind s.env.h = some error then some (s.note (.throws error why)) else none

def prepare (p : Program) : Option State := do
  let env ← intrinsic.initialize p.globals
  let (base,next) := match p.definition.parent with
    | none => (none,env)
    | some parent =>
      let (c,after) := install env parent.name functionPrototype (some objectPrototype)
      (some c,after)
  let parent := (base.map Installed.ctor).getD functionPrototype
  let (child,ready) := install next (some p.definition.name) parent (base.map Installed.proto)
  return {env := ready,child,parent := base}

inductive Exit where
  | normal
  | returned (value : JSVal)
  | raised (why : Why)
  deriving Repr, DecidableEq

abbrev Outcome := Exit × State

def Outcome.continue (out : Outcome) (k : State → Option Outcome) : Option Outcome :=
  match out.1 with
  | .normal => k out.2
  | _ => some out

theorem State.compared {s x y next} (ok : State.compare s x y = some next) :
    x = y ∧ next = s.note (.same x y) := by
  rw [State.compare] at ok
  split at ok
  · rename_i equal
    exact ⟨(Properties.same_iff _ _).mp equal,(Option.some.inj ok).symm⟩
  · cases ok

theorem State.matched {s why error next} (ok : State.expected s why error = some next) :
    why.kind s.env.h = some error ∧ next = s.note (.throws error why) := by
  rw [State.expected] at ok
  split at ok
  · rename_i matched
    exact ⟨matched,(Option.some.inj ok).symm⟩
  · cases ok
end JsProof.Test262.Classes.Derived
