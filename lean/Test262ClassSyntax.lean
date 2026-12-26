import ValueDomain

/- A closed class grammar. Every method has at most one parameter, a
   possible effect and a final expression. Its lexical owner is carried
   separately by the closure, even when the receiver is a subclass. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values

inductive Base where
  | self | owner
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Atom where
  | literal (v : Datum)
  | parameter
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | value (a : Atom)
  | scale (divide : Bool) (a : Atom) (factor : Nat)
  | capture (a : Atom)
  | raiseHarness (message : Text)
  | raiseType
  | raisePrimitive (a : Atom)
  | read (base : Base) (label : String)
  | write (base : Base) (label : String) (rhs : Atom)
  | call (base : Base) (label : String) (arg : Atom)
  | publicCall (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Body where
  effect : Option Action := none
  result : Action := .value (.literal .undef)
  deriving Repr, DecidableEq, Lean.ToExpr

-- Each suspended segment runs a possible effect then yields its value.
-- The last segment returns or throws. No next argument is bound here.
structure GeneratorBody where
  yields : List Body
  finish : Body
  deriving Repr, DecidableEq, Lean.ToExpr

inductive MethodKind where
  | ordinary | hidden | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

structure Field where
  name : String
  hidden : Bool
  init : Action
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Member where
  | field (f : Field)
  | method (name : String) (kind : MethodKind) (body : Body)
  | generator (name : String) (body : GeneratorBody)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Element where
  isStatic : Bool
  member : Member
  deriving Repr, DecidableEq, Lean.ToExpr

structure ClassDecl where
  name : String
  parent : Option String
  members : List Element
  deriving Repr, DecidableEq, Lean.ToExpr

structure Invocation where
  source : String
  method : String
  receiver : Option String
  arg : Datum
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Iteration where
  | direct (i : Invocation)
  | named (name : String)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Projection where
  | value | done
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Attempt where
  | invoke (i : Invocation)
  | construct (className : String)
  | resume (source : Iteration)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Statement where
  | make (variableName className : String)
  | iterator (name : String) (i : Invocation)
  | next (source : Iteration)
  | sameNext (source : Iteration) (part : Projection) (expected : Datum)
  | effect (i : Invocation)
  | captured (expected : Datum)
  | same (i : Invocation) (expected : Datum)
  | own (target : String) (prototype : Bool) (key : Text) (expected : Bool)
  | throws (test : Attempt)
  | throwsHarness (test : Attempt)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  classes : List ClassDecl
  statements : List Statement
  deriving Repr, DecidableEq, Lean.ToExpr

def Member.name : Member → String
  | .field f => f.name
  | .method name _ _ => name
  | .generator name _ => name

def Member.hidden : Member → Bool
  | .field f => f.hidden
  | .method _ kind _ => kind != .ordinary
  | .generator .. => false

def Element.collides (e k : Element) : Bool :=
  e.member.name == k.member.name && e.member.hidden == k.member.hidden &&
  (e.member.hidden || e.isStatic == k.isStatic)

def Action.declared (elements : List Element) : Action → Bool
  | .value _ | .scale .. | .capture _ | .publicCall _
  | .raiseHarness _ | .raiseType | .raisePrimitive _ => true
  | .read _ name | .write _ name _ | .call _ name _ =>
    elements.any fun e => e.member.hidden && e.member.name == name

def Body.declared (elements : List Element) (b : Body) : Bool :=
  b.result.declared elements && b.effect.all (Action.declared elements)

def Member.declared (elements : List Element) : Member → Bool
  | .field f => f.init.declared elements
  | .method _ _ body => body.declared elements
  | .generator _ body => body.finish.declared elements && body.yields.all (Body.declared elements)

def Element.complements (e k : Element) : Bool :=
  e.isStatic == k.isStatic && match e.member, k.member with
    | .method _ .getter _, .method _ .setter _
    | .method _ .setter _, .method _ .getter _ => true
    | _, _ => false

-- A same-name pair must be two complementary accessors on the same
-- target. Check references even in unused bodies.
def ClassDecl.checked (c : ClassDecl) : Bool :=
  c.members.all fun e =>
    let same := c.members.filter (e.collides ·)
    e.member.declared c.members &&
      (same.length == 1 || (same.length == 2 && same.any e.complements))

end JsProof.Test262.Classes
