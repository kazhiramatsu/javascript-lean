import Test262Class
import Test262ClassProbe

/-!
A class-evaluation profile for declaration-only Scripts, special member names
and explicit own-property checks. Use the shared class lexer, UTF-16 conversion,
ordinary heaps and private slots. Every accepted class must produce a binding.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Grammar
open Values Objects

abbrev Tokens := Classes.Tokens
abbrev lexAll := Classes.lexAll
abbrev JSVal := Objects.Value

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some a => exact ⟨a,rfl,ok⟩

structure Nested where
  name : String
  privateMethod : String
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Form where
  | field (initial : Option Nat)
  | ordinary (arg : Option String)
  | generator (arg : Option String)
  | getter (value : Option Nat)
  | setter (arg : String)
  | nested (code : Nested)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  name : String
  hidden : Bool
  isStatic : Bool
  form : Form
  deriving Repr, DecidableEq, Lean.ToExpr

def Entry.ctor (e : Entry) : Bool :=
  !e.hidden && !e.isStatic && e.name == "constructor"

def Entry.permitted (e : Entry) : Bool :=
  if e.ctor then
    match e.form with
    | .ordinary none => true
    | .nested inner => inner.privateMethod != "constructor"
    | _ => false
  else
    (!e.hidden || e.name != "constructor") &&
    (e.hidden || !e.isStatic || e.name != "prototype") &&
    (e.hidden || e.name != "hasOwnProperty") &&
    match e.form with
    | .field _ => e.name != "constructor"
    | .nested _ => false
    | _ => true

def Entry.sameName (a b : Entry) : Bool :=
  a.name == b.name && a.hidden == b.hidden && (a.hidden || a.isStatic == b.isStatic)

def Entry.pair (a b : Entry) : Bool :=
  a.isStatic == b.isStatic && match a.form,b.form with
    | .getter _,.setter _ | .setter _,.getter _ => true
    | _,_ => false

def Entry.compatible (a b : Entry) : Bool := !a.sameName b || a.pair b

-- Compare every pair. This is stricter than the public overwrite rules.
-- It excludes a third accessor and private static/instance collisions.
def permitted : List Entry → Bool
  | [] => true
  | e::es => e.permitted && es.all e.compatible && permitted es

structure Declaration where
  name : String
  expression : Bool
  entries : List Entry
  deriving Repr, DecidableEq, Lean.ToExpr

def Declaration.valid (d : Declaration) : Bool :=
  className d.name && !d.entries.isEmpty && permitted d.entries

def Declaration.deferred (d : Declaration) : Bool :=
  d.entries.any fun e => match e.form with
    | .nested _ => true
    | _ => false

def distinct : List Declaration → Bool
  | [] => true
  | c::cs => c.valid && !(cs.any (fun next => c.name == next.name)) && distinct cs

inductive Base where
  | ctor | proto | fresh
  deriving Repr, DecidableEq, Lean.ToExpr

structure Destination where
  name : String
  base : Base
  deriving Repr, DecidableEq, Lean.ToExpr

structure Reference where
  source : Destination
  key : String
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operand where
  | reference (ref : Reference)
  | number (value : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Assertion where
  | own (target : Destination) (key : Text)
  | equal (same : Bool) (left : Reference) (right : Operand)
  | verify (name : String) (key : Text) (writable : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  classes : List Declaration
  assertions : List Assertion
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.usesHelper (p : Program) : Bool :=
  p.assertions.any fun a => match a with
    | .verify .. => true
    | _ => false

def Program.valid (p : Program) (helper : Bool) : Bool :=
  !p.classes.isEmpty && distinct p.classes && (p.usesHelper == helper) &&
    p.assertions.all fun a => match a with
      | .own ⟨x,.fresh⟩ _ => !p.classes.any (fun d => d.name == x && d.deferred)
      | _ => true
end JsProof.Test262.Classes.Grammar
