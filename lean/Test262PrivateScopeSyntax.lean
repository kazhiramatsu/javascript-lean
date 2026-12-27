import Test262ClassRead
import Test262ClassInit
import Test262RealmNames

/-!
A public method may read, write or call a private member on this or a
parameter. A local arrow captures this. A nested strict function instead
uses a data binding initialized to this. Both forms are immediately called.
The only nested classes are anonymous initializers of named public fields.
One new private environment is created per evaluation, not per spelling.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

abbrev Tokens := Classes.Tokens

-- The shared lexer does not expose an arrow token. Reserve its colon
-- token, rejecting any literal colon token on the normal path. On the
-- fallback path, admit ASCII only and exclude source colons, escapes,
-- comments and templates.
-- Then the only changes are to contiguous => pairs outside quoted text.
def markArrows : Option Char → List Char → List Char
  | _, [] => []
  | none, '=' :: '>' :: rest => ':' :: markArrows none rest
  | none, c :: rest =>
    c :: markArrows (if c == '\'' || c == '"' then some c else none) rest
  | some q, c :: rest =>
    c :: markArrows (if c == q then none else some q) rest

def lexAll (s : String) : Result Tokens :=
  match Classes.lexAll s with
  | .ok ts =>
    if ts.any (fun t => t.kind == .colon) then reject "unsupported-token" "colon"
    else .ok ts
  | .error err =>
    if (bytes s).any (fun c => c.toNat ≥ 128 || c == ':' || c == '\\' || c == '/' || c.toNat == 96) then .error err
    else Classes.lexAll (String.ofList (markArrows none (bytes s)))

inductive Target where
  | self
  | argument (index : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive RHS where
  | value (v : Datum)
  | argument (index : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Op where
  | read | call | write (arg : RHS)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Capture where
  | direct | arrow | binding
  deriving Repr, DecidableEq, Lean.ToExpr

structure Access where
  target : Target
  label : String
  op : Op
  capture : Capture
  returns : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Exit where
  | constant (d : Datum)
  | harness
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Hidden where
  | field (d : Datum)
  | callable (value : Datum)
  | method (result : Exit)
  | getter (result : Exit)
  | setter (returns : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive MemberCode where
  | hidden (code : Hidden)
  | gate (body : Access) (getter : Bool)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Entry where
  isStatic : Bool
  name : String
  code : MemberCode
  deriving Repr, DecidableEq, Lean.ToExpr

structure Child where
  isStatic : Bool
  name : String
  entries : List Entry
  deriving Repr, DecidableEq, Lean.ToExpr

structure Class where
  name : String
  entries : List Entry
  children : List Child
  deriving Repr, DecidableEq, Lean.ToExpr

structure Path where
  root : String
  key : Option String
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Rebind where
  | same | fresh | other (path : Path)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Argument where
  | literal (v : Datum)
  | object (ref : Path)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  source : Path
  method : String
  receiver : Rebind
  args : List Argument
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expr where
  | call (req : Call)
  | read (path : Path) (key : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Cmd where
  | create (name : String) (cls : Option Path)
  | effect (req : Call)
  | same (expr : Expr) (expected : Datum)
  | throws (req : Call)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  base : Class
  cmds : List Cmd
  deriving Repr, DecidableEq, Lean.ToExpr

def Entry.hidden (e : Entry) : Bool :=
  match e.code with
  | .hidden _ => true
  | _ => false

-- Every access must resolve statically, including accesses on uncalled
-- gates. Name resolution is independent of declaration order and staticity.
def declares (entries : List Entry) (name : String) : Bool :=
  entries.any fun e => e.hidden && e.name == name

def levelOK (outer entries : List Entry) : Bool :=
  entries.all fun e =>
    let same := entries.filter fun f =>
      e.hidden == f.hidden && (e.hidden || e.isStatic == f.isStatic) && e.name == f.name
    same.length == 1 && match e.code with
      | .hidden _ => true
      | .gate a _ => declares entries a.label || declares outer a.label

def Class.valid (cl : Class) : Bool :=
  levelOK [] cl.entries && cl.children.all fun child =>
    levelOK cl.entries child.entries &&
    !(cl.entries.any fun e => !e.hidden && e.name == child.name && e.isStatic == child.isStatic) &&
    (cl.children.filter fun b => b.name == child.name && b.isStatic == child.isStatic).length == 1

def Cmd.observed : Cmd → Bool
  | .same .. | .throws _ => true
  | _ => false
end JsProof.Test262.Classes.PrivateScope
