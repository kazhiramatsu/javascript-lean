
import Test262AsyncPromise

/-! Closed syntax with no dynamic name resolution, user thenables or
mutable prototypes. A function expression, declaration or async arrow
uses the same body after validating its binding and every call site. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Async
open Values

inductive Expr where
  | lit (v : Datum)
  | localArg
  | read (name : String)
  | newObject
  | testError
  deriving Repr, Lean.ToExpr

inductive Effect where
  | report (argument : Expr)
  | check (expectedSame : Bool) (lhs rhs : Expr)
  | assign (name : String) (value : Expr)
  deriving Repr, Lean.ToExpr

-- Plain executor calls may resolve, reject, throw, or do nothing.
-- An optional destination observes the undefined return of the resolver.
inductive Executor where
  | call (reject : Bool) (x : Expr) (save : Option String)
  | raise (x : Expr)
  deriving Repr, Lean.ToExpr

inductive Start where
  | resolve (x : Expr)
  | reject (x : Expr)
  | construct (body : List Executor)
  | existing (name : String)
  deriving Repr, Lean.ToExpr

inductive Mode where
  | discard | ret | raise
  deriving Repr, Lean.ToExpr

inductive Instruction where
  | effect (op : Effect)
  | exit (reject : Bool) (result : Expr)
  | pause (mode : Mode) (input : Start)
  deriving Repr, Lean.ToExpr

structure Body where
  code : List Instruction
  cleanup : Option (List Instruction) := none
  deriving Repr, Lean.ToExpr

inductive Handler where
  | absent | done
  | callback (body : Body)
  deriving Repr, Lean.ToExpr

structure Pair where
  success : Handler
  failure : Handler
  deriving Repr, Lean.ToExpr

inductive Head where
  | start (input : Start)
  | asyncCall (body : Body)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | init (name : String) (x : Expr)
  | effect (op : Effect)
  | chain (head : Head) (links : List Pair) (save : Option String)
  | raise (x : Expr)
  deriving Repr, Lean.ToExpr

structure Program where
  statements : List Statement
  deriving Repr, Lean.ToExpr

def undef := Value.scalar .undef
def unitResult := Outcome.fulfilled undef

-- The destination and former completion survive a suspension in finally.
structure Frame where
  dest : Nat
  arg : Value
  fallback : Outcome
  cleanup : Option (List Instruction)
  deriving Repr

inductive Reaction where
  | link (dest : Nat) (handlers : Pair)
  | resume (frame : Frame) (mode : Mode) (rest : List Instruction)
  deriving Repr

inductive Event where
  | start (dest : Nat)
  | pause (dest promise : Nat)
  | resume (dest : Nat) (input : Outcome)
  | link (dest : Nat) (input : Outcome)
  | check (ok : Bool)
  | done (reason : Value)
  deriving Repr, DecidableEq

structure Runtime where
  promises : State Reaction := {}
  globals : List (String × Value) := []
  nextObject : Nat := 0
  reports : List Value := []
  checks : Bool := true
  trace : List Event := []
  deriving Repr

def Runtime.push (s : Runtime) (e : Event) : Runtime := { s with trace := s.trace ++ [e] }

def Runtime.bindVar (s : Runtime) (name : String) (v : Value) : Runtime :=
  { s with globals := (name,v) :: s.globals }

def Runtime.read (s : Runtime) (name : String) : Option Value :=
  (s.globals.find? (fun p => p.1 == name)).map Prod.snd

def Runtime.store (s : Runtime) (name : String) (v : Value) : Option Runtime := do
  guard (s.read name).isSome
  return s.bindVar name v

def Runtime.report (s : Runtime) (v : Value) : Runtime :=
  { (s.push (.done v)) with reports := s.reports ++ [v] }

def Runtime.alloc (s : Runtime) : Runtime := { s with promises := s.promises.alloc }

def Runtime.settle (s : Runtime) (id : Nat) (r : Outcome) : Option Runtime := do
  let ps ← s.promises.settle id r
  return { s with promises := ps }

def Runtime.subscribe (s : Runtime) (id : Nat) (k : Reaction) : Option Runtime := do
  let ps ← s.promises.subscribe id k
  return { s with promises := ps }

def outcome (reject : Bool) (x : Value) : Outcome :=
  if reject then .rejected x else .fulfilled x

def Runtime.eval (s : Runtime) (arg : Value) : Expr → Option (Value × Runtime)
  | .lit d => some (.scalar d,s)
  | .localArg => some (arg,s)
  | .read name => do return (← s.read name,s)
  | .newObject => some (.object s.nextObject,{ s with nextObject := s.nextObject + 1 })
  | .testError => some (.testError s.nextObject,{ s with nextObject := s.nextObject + 1 })

-- A successful effect returns none in the first component. An abrupt effect
-- carries the thrown value. An unsupported program returns outer none.
def Runtime.effect (s : Runtime) (arg : Value) : Effect → Option (Option Value × Runtime)
  | .report x => do
    let (v,t) ← s.eval arg x
    return (none,t.report v)
  | .assign name x => do
    let (v,t) ← s.eval arg x
    return (none,← t.store name v)
  | .check expected lhs rhs => do
    let (a,t) ← s.eval arg lhs
    let (b,u) ← t.eval arg rhs
    if expected == a.same b then return (none,u.push (.check true))
    let v := u.push (.check false)
    return (some (.testError v.nextObject),
      { v with nextObject := v.nextObject + 1, checks := false })

def executor (id : Nat) (arg : Value) (s : Runtime) : List Executor → Option Runtime
  | [] => some s
  | .raise x :: _ => do
    let (v,t) ← s.eval arg x
    t.settle id (.rejected v)
  | .call reject x save :: rest => do
    let (v,t) ← s.eval arg x
    let u ← t.settle id (outcome reject v)
    let w ← match save with
      | none => some u
      | some name => u.store name undef
    executor id arg w rest

-- PromiseResolve(%Promise%, v) reuses native promises of this realm.
-- The reader does not permit alternate constructors, then getters or species.
def start (s : Runtime) (arg : Value) : Start → Option (Nat × Runtime)
  | .existing name => do
    let .promise id ← s.read name | none
    return (id,s)
  | .resolve x => do
    let (v,t) ← s.eval arg x
    if let .promise id := v then return (id,t)
    let id := t.promises.fresh
    return (id,← t.alloc.settle id (.fulfilled v))
  | .reject x => do
    let (v,t) ← s.eval arg x
    let id := t.promises.fresh
    return (id,← t.alloc.settle id (.rejected v))
  | .construct code => do
    let id := s.promises.fresh
    return (id,← executor id arg s.alloc code)

end JsProof.Test262.Async
