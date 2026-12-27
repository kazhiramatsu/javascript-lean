import Test262UpdateLex

/-!
Targets may be parenthesized, qualified by the Script global or
followed by field and numeric element accesses. Literal containers
hold one nested datum with optional leading primitive elements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)

structure Target where
  binding : String
  path : List Key
  deriving Repr, Lean.ToExpr

inductive Subject where
  | read (t : Target)
  | update (op : Operation) (t : Target)
  deriving Repr, Lean.ToExpr

structure Expr where
  testNaN : Bool
  term : Subject
  deriving Repr, Lean.ToExpr

inductive Container where
  | field (name : String)
  | items (leading : List V)
  deriving Repr, Lean.ToExpr

inductive Init where
  | data (outer : List Container) (value : V)
  | empty
  | function (v : V)
  | wrapper (b : Brand) (v : V)
  | evaluate (expr : Expr)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | direct (v : V)
  | sum (subtract : Bool) (a b : Number)
  deriving Repr, Lean.ToExpr

inductive Command where
  | declare (x : String)
  | initialize (x : String) (v : Init)
  | assign (t : Target) (v : V)
  | run (op : Operation) (t : Target)
  | check (mode : Compound.Comparison) (e : Expr) (right : Expected)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

def Command.declares : Command → Option String
  | .declare x | .initialize x _ => some x
  | _ => none

def Command.observes : Command → Bool
  | .check .. => true
  | _ => false

def Command.updates : Command → Bool
  | .run .. | .initialize _ (.evaluate ⟨_,.update ..⟩) | .check _ ⟨_,.update ..⟩ _ => true
  | _ => false
end JsProof.Test262.Update
