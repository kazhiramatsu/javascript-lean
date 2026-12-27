import Test262Class
import Test262ClassProbe
import Test262RuntimeLex
import Test262GlobalNames

/-!
A closed Script fragment for synchronous derived construction. The shared
lexer preserves line breaks inside comments. No evaluated string, proxy,
subclass hook, decorator or ambient class binding is available.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

abbrev JSVal := Objects.Value
abbrev Token := Runtime.Token
abbrev Tokens := Runtime.Tokens
abbrev Tag := Runtime.Lexeme

def lexAll (body : String) : Result Tokens :=
  match Runtime.Lex.scan false ((bytes body).length+1) false (bytes body) with
  | none => reject "syntax" "unsupported derived class token"
  | some ts => .ok ts

theorem scanned {body ts} (ok : lexAll body = .ok ts) :
    Runtime.Lex.Scanned false false (bytes body) ts := by
  rw [lexAll] at ok
  split at ok
  · cases ok
  · rename_i found
    cases ok
    exact Runtime.Lex.scan_sound found

theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v := by
  cases m with
  | none => cases ok
  | some x => exact ⟨x,rfl,ok⟩

def eligible (x : String) : Bool :=
  Realm.scriptIdentifier x && (bytes x).all (fun c => c != '$')

def lower (x : String) : Bool :=
  eligible x && (bytes x).head?.any (fun c => 'a' ≤ c && c ≤ 'z')

def upper (x : String) : Bool :=
  eligible x && (bytes x).head?.any (fun c => 'A' ≤ c && c ≤ 'Z')

inductive Close where
  | raise (name : String)
  | invoke (method : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Init where
  | counter | uninitialized | error | iterator (close : Close)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Global where
  name : String
  initial : Init
  deriving Repr, DecidableEq, Lean.ToExpr

structure Parent where
  name : Option String
  writes : Option Nat := none
  increments : Option String := none
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Stored where
  | variable (name : String)
  | property (receiver name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Term where
  | literal (v : Datum)
  | symbol
  | self
  | fresh (save : Option String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ErrorKind where
  | reference | typeError | harness
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Access where
  | readThis | invokeSuper
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Op where
  | returns (value : Term)
  | throwNull
  | invoke (closure : Option String)
  | increment (name : String)
  | check (name : String) (value : Nat)
  | test (expected : ErrorKind) (action : Access)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Attempt where
  body : List Op
  handler : Option (String × List Op)
  finalizer : Option (List Op)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Step where
  | perform (op : Op)
  | attempt (code : Attempt)
  | forOf (binding source : String) (term : Term)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Constructor where
  arrow : Option Stored
  steps : List Step
  deriving Repr, DecidableEq, Lean.ToExpr

structure Definition where
  name : String
  expression : Bool
  parent : Option Parent
  field : Option String
  constructor : Option Constructor
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Start where
  | skip
  | assign (dest : String)
  | discard
  | expect (error : ErrorKind) (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Path where
  root : String
  keys : List String
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operand where
  | literal (v : Datum)
  | path (p : Path)
  | typeOf (p : Path)
  | prototypeOf (p : Path)
  | instanceOf (name target : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Assertion where
  lhs : Operand
  rhs : Operand
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  globals : List Global
  definition : Definition
  construction : Start
  assertions : List Assertion
  deriving Repr, DecidableEq, Lean.ToExpr

-- The constructor is free to close over a zero-argument super arrow.
-- Catch bindings and the unused for-of variable must not shadow aliases
-- or Script bindings, even in code paths that will never run.
def Program.disjoint (p : Program) (x : String) : Bool :=
  lower x && !p.globals.any (fun g => g.name == x) &&
    (match p.construction with
     | .assign y => x != y
     | _ => true)

def Program.localOK (p : Program) (c : Constructor) : Bool :=
  let alias := match c.arrow with | some (.variable name) => some name | _ => none
  let free := fun x => p.disjoint x && alias != some x
  alias.all p.disjoint && c.steps.all fun step =>
    match step with
    | .attempt a => a.handler.all (fun pair => free pair.1)
    | .forOf x .. => free x
    | _ => true

def Program.valid (p : Program) : Bool :=
  (p.definition.constructor.all p.localOK) &&
  (match p.construction with
   | .skip => p.definition.constructor.isNone && !p.assertions.isEmpty
   | .assign name => !p.globals.any (fun g => g.name == name)
   | _ => true)
end JsProof.Test262.Classes.Derived
