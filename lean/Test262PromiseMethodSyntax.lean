import Test262AsyncPost
import Test262RuntimeLex
import Test262RealmNames

/-!
A closed Script fragment for native Promise reaction chains in one realm.
Expressions have no implicit calls. A getter on an explicit then property
can throw. The two resolver parameters of a user executor or a custom
then method may be called, saved or called again. The only mutable data
container exposed to ordinary reaction handlers is the sequence array.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PromiseMethod
open Values
open Async (Outcome)

inductive Expr where
  | literal (v : Datum)
  | read (name : String)
  | argument
  | newObject
  | testError
  | errorObject
  | arity
  | length
  deriving Repr, Lean.ToExpr

def undefined := Expr.literal .undef

inductive Test where
  | same (left right : Expr)
  | strict (left right : Expr)
  | truth (x : Expr)
  | typeError (x : Expr)
  | isPromise (x : Expr)
  | sequence
  deriving Repr, Lean.ToExpr

inductive Command where
  | report (x : Expr)
  | assert (check : Test)
  | unless (check : Test) (message : Text)
  | push (x : Expr)
  | exit (reject : Bool) (x : Expr)
  deriving Repr, Lean.ToExpr

inductive Handler where
  | absent
  | done
  | callback (body : List Command)
  deriving Repr, Lean.ToExpr

inductive Link where
  | thenPair (ok err : Handler)
  | cleanup (f : Handler)
  deriving Repr, Lean.ToExpr

inductive Call where
  | invoke (reject : Bool) (x : Expr)
  | save (name : String) (reject : Bool)
  | test (check : Test)
  | receiver (x : Expr)
  | raise (x : Expr)
  | push (x : Expr)
  deriving Repr, Lean.ToExpr

inductive Head where
  | existing (name : String)
  | immediate (reject : Bool) (x : Expr)
  | construct (body : List Call)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | reserve (name : String)
  | init (name : String) (x : Expr)
  | array
  | push (x : Expr)
  | test (check : Test)
  | poison (name : String) (x : Expr)
  | accessor (name : String) (x : Expr)
  | thenable (name : String) (body : List Call)
  | wrapper (name : String) (x : Expr)
  | overrideThen (name : String) (body : List Call)
  | chain (start : Head) (links : List Link) (save : Option String)
  | invoke (name : String) (x : Expr)
  deriving Repr, Lean.ToExpr

structure Program where
  statements : List Statement
  deriving Repr, Lean.ToExpr

-- A token represents the shared AlreadyResolved cell of a pair. The
-- pair made by an assimilation job is fresh even for the same promise.
structure Pair where
  dest : Nat
  token : Nat
  deriving Repr, DecidableEq

inductive Binding where
  | value (x : Async.Value)
  | resolver (cap : Pair) (reject : Bool)
  deriving Repr

inductive Method where
  | builtin
  | wrapper (x : Expr)
  | custom (code : List Call)
  deriving Repr

inductive Then where
  | none
  | accessor (exception : Expr)
  | callable (method : Method)
  deriving Repr

inductive Tag where
  | reaction (cap : Pair) (link : Link)
  | assimilate (dest : Nat) (receiver : Async.Value) (method : Method)
  | forward (target ignored : Pair)
  | restore (cap : Pair) (original : Outcome)
  deriving Repr

abbrev Job := Async.Job Tag

inductive Event where
  | claim (cap : Pair) (requested : Outcome)
  | get (value : Async.Value)
  | self (dest error : Nat)
  | deferred (dest : Nat) (receiver : Async.Value)
  | dispatch (dest : Nat) (receiver : Async.Value)
  | settle (dest : Nat) (result : Outcome)
  | install (source dest : Nat)
  | handler (dest : Nat) (input : Outcome)
  | argumentCount (n : Nat)
  | push (value : Async.Value)
  deriving Repr, DecidableEq

structure World where
  tasks : Async.State Tag := {}
  host : Async.Runtime := {}
  globals : List (String × Binding) := []
  nextPair : Nat := 0
  claimed : List Nat := []
  nextObject : Nat := 0
  typeErrors : List Nat := []
  methods : List (Async.Value × Then) := []
  array : Bool := false
  sequence : List Async.Value := []
  helpers : Bool := false
  trace : List Event := []
  deriving Repr

def lookup {K A : Type} [DecidableEq K] (key : K) : List (K × A) → Option A
  | [] => none
  | (k,v) :: rest => if key = k then some v else lookup key rest

def World.log (s : World) (e : Event) : World := { s with trace := s.trace ++ [e] }

def World.bind (s : World) (name : String) (v : Binding) :=
  { s with globals := (name,v) :: s.globals }

def World.put (s : World) (name : String) (v : Binding) : Option World := do
  let some (.value (.scalar .undef)) := lookup name s.globals | none
  return s.bind name v

def World.read (s : World) (name : String) : Option Async.Value := do
  let .value v ← lookup name s.globals | none
  return v

def World.getThen (s : World) (v : Async.Value) : Then :=
  match lookup v s.methods with
  | some desc => desc
  | none => match v with
    | .promise _ => .callable .builtin
    | _ => .none

def World.original (s : World) (id : Nat) : Bool :=
  (lookup (.promise id) s.methods).isNone

def number (n : Nat) := Async.Value.scalar (.number (Number.ofNat n))

structure Frame where
  arity : Nat := 0
  arg : Async.Value := Async.undef

def World.eval (s : World) (frame : Frame) : Expr → Option (Async.Value × World)
  | .literal v => some (.scalar v,s)
  | .read name => do return (← s.read name,s)
  | .argument => some (frame.arg,s)
  | .newObject | .errorObject => some (.object s.nextObject,{ s with nextObject := s.nextObject+1 })
  | .testError => some (.testError s.nextObject,{ s with nextObject := s.nextObject+1 })
  | .arity => some (number frame.arity,s)
  | .length => do
    guard s.array
    return (number s.sequence.length,s)

-- promiseHelper.js checks that each element is the successor of its
-- index. The sequence contains no holes and has the built-in prototype.
def successive : Nat → List Async.Value → Bool
  | _, [] => true
  | i, v :: tail => v.same (number (i+1)) && successive (i+1) tail

def strictEqual : Async.Value → Async.Value → Bool
  | .scalar a,.scalar b => Harness.strict a b
  | a,b => decide (a = b)

def World.test (s : World) (frame : Frame) : Test → Option (Bool × World)
  | .same x y => do
    let (a,t) ← s.eval frame x
    let (b,u) ← t.eval frame y
    return (a.same b,u)
  | .strict x y => do
    let (a,t) ← s.eval frame x
    let (b,u) ← t.eval frame y
    return (strictEqual a b,u)
  | .truth x => do
    let (a,t) ← s.eval frame x
    return (a.truth,t)
  | .typeError x => do
    let (a,t) ← s.eval frame x
    match a with
    | .object id => return (s.typeErrors.contains id,t)
    | .scalar .null | .scalar .undef => none
    | _ => return (false,t)
  | .isPromise x => do
    let (a,t) ← s.eval frame x
    let .promise _ := a | return (false,t)
    return (true,t)
  | .sequence => do
    guard (s.helpers && s.array)
    return (successive 0 s.sequence,s)

def World.append (s : World) (f : Frame) (x : Expr) : Option World := do
  guard (s.array && decide (s.sequence.length < 4294967295))
  let (v,t) ← s.eval f x
  return { t.log (.push v) with sequence := t.sequence ++ [v] }

def World.report (s : World) (v : Async.Value) : World := { s with host := s.host.report v }

def World.check (s : World) (ok : Bool) : World :=
  { s with host := { s.host.push (.check ok) with checks := s.host.checks && ok } }

end JsProof.Test262.PromiseMethod
