import Test262ForOfScopeAddress

/-!
One optional iteration with array binding initialization. Preserve
when each read or closure is evaluated. The expression environment
ends before initialization, and the loop body ends before the probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
inductive Site where
  | before | expr | decl | body | current
  deriving Lean.ToExpr, DecidableEq

structure State where
  memory : Memory
  before : Option Closure := none
  expr : Option Closure := none
  decl : Option Closure := none
  body : Option Closure := none

def State.capture (s : State) (target : Site) (env : Environment)
    (code : Body := .returning) : State :=
  let f := some (Closure.mk env code)
  match target with
  | .before => { s with before := f }
  | .expr => { s with expr := f }
  | .decl => { s with decl := f }
  | .body => { s with body := f }
  | .current => s

def State.call (s : State) : Site → Option Answer
  | .before => s.before.bind fun f => f.invoke s.memory
  | .expr => s.expr.bind fun f => f.invoke s.memory
  | .decl => s.decl.bind fun f => f.invoke s.memory
  | .body => s.body.bind fun f => f.invoke s.memory
  | .current => load s.memory globals

def State.setOuter (s : State) (v : Atom) :=
  { s with memory := s.memory.outerWrite v }

structure Probe where
  site : Site
  expected : Answer
  deriving Lean.ToExpr

def Probe.test (s : State) (p : Probe) :=
  decide (s.call p.site = some p.expected)

inductive Expr where
  | constant (v : Atom)
  | capture (code : Body)
  | evalVar (v : Atom)
  deriving Lean.ToExpr

/-- The permitted direct eval contains one var statement targeting
the same global var x. Its empty completion gives undefined. The
closure object used as an ignored element has no further operations. -/
def evaluate (where_ : Environment) (s : State) : Expr → Atom × State
  | .constant v => (v,s)
  | .capture code => (.object 0,s.capture .expr where_ code)
  | .evalVar v => (.undef,s.setOuter v)

def row (where_ : Environment) : State → List Expr → List Atom × State
  | s,[] => ([],s)
  | s,e::es =>
    let here := evaluate where_ s e
    let rest := row where_ here.2 es
    (here.1::rest.1,rest.2)

def atValue : List Atom → Nat → Atom
  | [],_ => .undef
  | x::_,0 => x
  | _::xs,n+1 => atValue xs n

/-- The first field can initialize x. All fields up to the default
target are ignored, but their initializer expressions already ran. -/
structure Pattern where
  binds : Bool
  defaultIndex : Nat
  deriving Lean.ToExpr

def enter (s : State) (binds : Bool) (x : Atom) : Environment × State :=
  if binds then
    (s.memory.fresh globals false,{ s with memory := s.memory.bind false x })
  else (none::globals,s)

def initializePattern (s : State) (pattern : Pattern) (xs : List Atom) : Environment × State :=
  let binding := enter s pattern.binds (atValue xs 0)
  let value := atValue xs pattern.defaultIndex
  if value = .undef then (binding.1,binding.2.capture .decl binding.1)
  else binding

inductive Statement where
  | capture
  | reassign (v : Atom)
  deriving Lean.ToExpr

def statement (env : Environment) (s : State) (body : Statement) : State :=
  let current := match body with
    | .capture => s
    | .reassign v => s.setOuter v
  current.capture .body env

inductive Timing where
  | absent | beforeLet | beforeVar | afterLet
  deriving Lean.ToExpr

structure Experiment where
  outside : Atom
  before : Timing
  pattern : Pattern
  expression : Bool
  iteration : Option (List Expr × Statement)
  checks : List Probe
  deriving Lean.ToExpr

def prepare (p : Experiment) : State :=
  let start : State := { memory := { outside := match p.before with
    | .beforeVar => .initialized .undef
    | _ => .tdz } }
  let bound := match p.before with
    | .beforeLet | .beforeVar => (start.capture .before globals).setOuter p.outside
    | .absent => start.setOuter p.outside
    | .afterLet => (start.setOuter p.outside).capture .before globals
  if p.expression then bound.capture .expr (temporary globals p.pattern.binds) .probeType
  else bound

def perform (p : Experiment) : State :=
  let s := prepare p
  match p.iteration with
  | none => s
  | some (xs,body) =>
    let values := row (temporary globals p.pattern.binds) s xs
    let frame := initializePattern values.2 p.pattern values.1
    statement frame.1 frame.2 body

def Experiment.check (p : Experiment) : Bool :=
  p.checks.all (Probe.test (perform p))

theorem experiment_iff {p : Experiment} :
    p.check = true ↔ ∀ q ∈ p.checks, (perform p).call q.site = some q.expected := by
  rw [Experiment.check,Values.checked_all]
  constructor
  · intro ok q mem
    exact of_decide_eq_true (ok q mem)
  · intro ok q mem
    exact decide_eq_true (ok q mem)

end JsProof.Test262.ForOf.Lexical
