import Test262Class
import Test262PrivateScopeResolve
import Test262RealmNames
import ObjectRules

/-!
Class evaluation and private method identity. The two namespace levels
are lexical. Prototype inheritance is represented independently. Only
the private names project into the shared resolver. Field contents,
callability and accessor behavior are supplied by the runtime slots.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

abbrev Tokens := Classes.Tokens
abbrev lexAll := Classes.lexAll
theorem splitBind {A B : Type} {m : Option A} {f : A → Option B} {v : B}
    (ok : (m >>= f) = some v) : ∃ a, m = some a ∧ f a = some v :=
  PrivateScope.splitBind ok

inductive Target where
  | receiver
  | captured
  | argument (i : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive RHS where
  | value (v : Datum)
  | parameter (i : Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operation where
  | read
  | write (right : RHS)
  | invoke (rebind : Option Nat)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Access where
  base : Target
  label : String
  op : Operation
  returns : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Body where
  | constant (d : Datum)
  | argument
  | harness
  | data (label : String)
  | save (label : String)
  | parent (key : String)
  | saveParent (label key : String)
  | access (a : Access)
  | nested
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Role where
  | field | method | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

structure Item where
  label : String
  isStatic : Bool
  hidden : Bool
  role : Role
  arity : Nat
  body : Body
  deriving Repr, DecidableEq, Lean.ToExpr

structure Inner where
  key : String
  factory : Bool
  capture : Bool
  derived : Bool
  items : List Item
  deriving Repr, DecidableEq, Lean.ToExpr

structure Shape where
  items : List Item
  child : Option Inner
  deriving Repr, DecidableEq, Lean.ToExpr

structure Definition where
  name : String
  parent : Option String
  shape : Shape
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Atom where
  | ref (name : String)
  | fresh (target : String) (member : Option String)
  | value (d : Datum)
  | record (field : Option (String × Datum))
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Post where
  | none | call (receiver : Atom) | read (key : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  base : Atom
  key : String
  rebind : Option Atom
  args : List Atom
  post : Post
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Expr where
  | atom (arg : Atom)
  | member (base : Atom) (key : String)
  | invoke (call : Call)
  | factory (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Factory where
  name : String
  instantiate : Bool
  items : List Item
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Cmd where
  | declare (d : Definition)
  | bind (name : String) (expr : Expr)
  | action (q : Call)
  | throws (q : Call)
  | compare (same : Bool) (lhs rhs : Expr)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  factory : Option Factory
  cmds : List Cmd
  deriving Repr, DecidableEq, Lean.ToExpr

def distinct : List String → Bool
  | [] => true
  | x::xs => !xs.contains x && distinct xs

def names (items : List Item) : List PrivateScope.Entry :=
  items.filterMap fun i => if i.hidden then
    some ⟨i.isStatic,i.label,.hidden (.field .undef)⟩
  else none

def collides (a b : Item) : Bool :=
  a.label == b.label && a.hidden == b.hidden && (a.hidden || a.isStatic == b.isStatic)

def validLevel (outer here : List Item) : Bool :=
  here.all fun item =>
    (here.filter (collides item)).length == 1 &&
    match item.body with
    | .access a => PrivateScope.declares (names here) a.label ||
        PrivateScope.declares (names outer) a.label
    | _ => true

def Shape.valid (s : Shape) : Bool :=
  validLevel [] s.items && s.child.all (fun c =>
    validLevel s.items c.items &&
    (c.factory || !(s.items.any (fun i => !i.hidden && !i.isStatic && i.label == c.key))))

def Cmd.binding : Cmd → Option String
  | .declare d => some d.name
  | .bind key _ => some key
  | _ => none

def Cmd.assertion : Cmd → Bool
  | .compare .. | .throws _ => true
  | _ => false

def Cmd.introduces : Cmd → Bool
  | .declare _ => true
  | _ => false

def Program.valid (p : Program) : Bool :=
  (p.factory.isSome || p.cmds.any Cmd.introduces) && p.cmds.any Cmd.assertion &&
  distinct ((p.factory.map Factory.name).toList ++ p.cmds.filterMap Cmd.binding)

theorem observable {p : Program} (ok : p.valid = true) :
    p.cmds.any Cmd.assertion = true := by
  rw [Program.valid,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ok.1.2
end JsProof.Test262.Classes.Fresh
