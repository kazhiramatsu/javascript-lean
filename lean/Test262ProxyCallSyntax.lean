import Test262ProxyOriginRead
import Test262ProxyOriginSetup
import ObjectToDescriptor

/-!
The Script fragment makes one plain Proxy. It distinguishes the original
receiver, target, handler, call context, argument list and newTarget.
Trap bodies and assertion operands keep their binding names.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCall
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ProxyOrigin.lexAll
abbrev Method := ProxyOrigin.Method

inductive Keys where
  | enumerable | names | symbols
  deriving Repr, Lean.ToExpr

inductive Term where
  | value (v : V)
  | binding (x : String)
  | self
  | own (x : String) (k : Key)
  | count (x : String)
  deriving Repr, Lean.ToExpr

inductive Link where
  | fixed (k : Key)
  | computed (x : String)
  deriving Repr, Lean.ToExpr

inductive Intro where
  | cells (xs : List String)
  | fresh (x : String) (spec : ProxyOrigin.Target)
  | symbol (x : String)
  | scalar (x : String) (v : V)
  | array (x : String) (size : Nat) (elements : List V)
  | child (x base : String)
  | writeSymbol (obj tag : String) (v : V)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | same (a b : Term)
  | truth (v : Term)
  deriving Repr, Lean.ToExpr

inductive Inner where
  | assign (x : String) (v : Term)
  | bind (x : String) (v : Term)
  | check (a : Expect)
  | reparent (x y : String)
  deriving Repr, Lean.ToExpr

inductive Exit where
  | term (a : Term)
  | object
  | add (field x y : String)
  | remove (obj prop : String)
  | has (prop obj : String)
  | own (obj prop : String)
  | extensible (x : String)
  | prevent (x : String)
  | keys (which : Keys) (x : String)
  | construct (x : String) (args : List Term)
  deriving Repr, Lean.ToExpr

structure Trap where
  wrapped : Bool
  method : Method
  params : List String
  work : List Inner
  exit : Exit
  deriving Repr, Lean.ToExpr

structure Setup where
  before : List Intro
  registration : String
  trap : Trap
  proxy : String
  target : String
  handler : String
  deriving Repr, Lean.ToExpr

inductive Request where
  | read (x : String) (k : Link)
  | write (x : String) (k : Link) (v : Term)
  | has (x : String) (k : Link) (throughChild : Bool)
  | remove (x : String) (k : Link)
  | define (x : String) (k : Link) (d : String)
  | own (x : String) (k : Link)
  | keys (x : String) (which : Keys)
  | proto (x : String)
  | reparent (x base : String)
  | extensible (x : String)
  | prevent (x : String)
  | apply (x : String) (context : Term) (args : List Term)
  | construct (x : String) (args : List Term) (newTarget : Option String)
  deriving Repr, Lean.ToExpr

inductive Output where
  | discard | save (x : String) | check (expected : Term)
  deriving Repr, Lean.ToExpr

inductive Command where
  | intro (i : Intro)
  | reset (x : String) (v : Term)
  | observe (a : Expect)
  | run (op : Request) (out : Output)
  deriving Repr, Lean.ToExpr

structure Program where
  setup : Setup
  commands : List Command
  deriving Repr, Lean.ToExpr
end JsProof.Test262.ProxyCall
