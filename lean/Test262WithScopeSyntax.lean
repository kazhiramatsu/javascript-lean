import Test262ProxyWithTerms

/-!
Closed, sloppy Scripts with ordinary object environments. Non-strict
delete, var initializers, parameterless call and construction, and abrupt
control flow are distinguished from the trailing harness checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.WithScope
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev Tokens := Runtime.Tokens
def lexAll := ProxyWith.lexAll

inductive Atom where
  | literal (v : V)
  | name (x : String)
  | field (x key : String)
  | self (key : String)
  deriving Repr, Lean.ToExpr

inductive Entry where
  | data (v : V)
  | method (result : V)
  deriving Repr, Lean.ToExpr

abbrev Literal := List (String × Entry)

inductive Right where
  | atom (a : Atom)
  | remove (x : String)
  | literal (fields : Literal)
  deriving Repr, Lean.ToExpr

inductive Place where
  | name (x : String)
  | self (key : String)
  deriving Repr, Lean.ToExpr

inductive Sink where
  | discard
  | store (place : Place)
  | initialize (x : String)
  deriving Repr, Lean.ToExpr

def Sink.declared : Sink → List String
  | .initialize x => [x]
  | _ => []

structure Condition where
  left : Atom
  right : Atom
  equal : Bool
  deriving Repr, Lean.ToExpr

structure Diagnostic where
  text : Text
  showValue : Option Atom
  deriving Repr, Lean.ToExpr

inductive Stmt where
  | skip
  | seq (first rest : Stmt)
  | declare (x : String)
  | put (sink : Sink) (value : Right)
  | closure (sink : Sink) (body : Stmt)
  | declaration (name : String) (body : Stmt)
  | eager (sink : Sink) (name : Option String) (body : Stmt)
  | call (sink : Sink) (ctor : Bool) (x : String)
  | objectScope (x : String) (body : Stmt)
  | once (body : Stmt)
  | each (x source : String) (body : Stmt)
  | branch (test : Condition) (body : Stmt)
  | attempt (body : Stmt) (name : String) (handler : Stmt)
  | stop
  | raise (v : Atom)
  | leave (v : Atom)
  | failIf (test : Condition) (error : Diagnostic)
  | same (a b : Atom)
  | probe (x : String) (message : Text) (caught : String)
  deriving Repr, Lean.ToExpr

-- Descend through blocks even after an unconditional abrupt statement,
-- but do not collect declarations from nested function bodies.
def Stmt.vars : Stmt → List String
  | .seq a b => a.vars ++ b.vars
  | .declare x | .declaration x _ => [x]
  | .put dest _ | .closure dest _ | .eager dest .. | .call dest .. => dest.declared
  | .objectScope _ b | .once b | .branch _ b => b.vars
  | .each x _ b => x :: b.vars
  | .attempt b _ h => b.vars ++ h.vars
  | _ => []

def Stmt.functions : Stmt → List (String × Stmt)
  | .seq a b => a.functions ++ b.functions
  | .declaration x body => [(x,body)]
  | _ => []

def Stmt.endsCheck : Stmt → Bool
  | .seq _ b => b.endsCheck
  | .failIf .. | .same .. | .probe .. => true
  | _ => false

structure Program where
  code : Stmt
  deriving Repr, Lean.ToExpr

theorem vars_after_raise {a b} : Stmt.vars (.seq (.raise a) b) = b.vars := rfl
theorem vars_after_return {a b} : Stmt.vars (.seq (.leave a) b) = b.vars := rfl
theorem vars_in_with {x b} : Stmt.vars (.objectScope x b) = b.vars := rfl
theorem closure_boundary {x b} :
    Stmt.vars (.closure (.initialize x) b) = [x] := rfl
end JsProof.Test262.WithScope
