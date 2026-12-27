import Test262TlaWorld
import Test262RuntimeLex
import Test262RealmNames
import ObjectArraySearchWindow

/-!
Isolated async Modules. A top-level await determines the execution
capability. The independent Test262 async flag selects the host monitor.
No file name, expected outcome or pre-decoded fixture enters this syntax.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleAsync
open Values

abbrev V := Async.Value
abbrev Outcome := Async.Outcome
abbrev normal := ModuleAwait.normal
abbrev undef := ModuleAwait.undef
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

-- A callback can read a captured module binding when the job runs.
-- The argument positions and return are intentionally restricted.
inductive Input where
  | literal (value : Datum)
  | name (binding : String)
  deriving Lean.ToExpr, Repr

inductive Method where
  | fulfill (value : Input)
  | reject (reason : Input)
  | raise (reason : Input)
  deriving Lean.ToExpr, Repr

inductive Edit where
  | increment (n : Nat)
  | put (value : Datum)
  deriving Lean.ToExpr, Repr

-- Object identity suffices for plain records, symbols, regular
-- expressions, Test262 errors and functions in the admitted operations.
inductive Entity where
  | ordinary | symbol | regexp | error
  | function (result : Datum)
  | inert (thenValue : Datum)
  | callable (method : Method)
  | getter (key binding : String) (edit : Edit)
  | builtin (name : String)
  deriving Lean.ToExpr, Repr

inductive Expr where
  | value (input : Input)
  | allocate (entity : Entity)
  | invoke (f : String)
  | read (x key : String)
  | promise (reject : Bool) (input : Input)
  | construct (reject : Bool) (datum : Datum)
  | chain (parent : Expr) (byFactor : Nat)
  | wait (arg : Expr)
  | discard (arg : Expr)
  | inspect (ctor memberName : String)
  deriving Lean.ToExpr, Repr

inductive Code where
  | skip
  | seq (first next : Code)
  | declare (x : String) (init : Option Expr)
  | function (x : String) (result : Datum)
  | assign (x : String) (init : Expr)
  | edit (x : String) (edit : Edit)
  | expr (e : Expr)
  | observe (equal : Bool) (left right : Expr)
  | done (failure : Option Text)
  | branch (test : Expr) (yes no : Code)
  | attempt (body : Code) (binding : String) (handler : Code)
  deriving Lean.ToExpr, Repr

abbrev Program := Code

def Expr.suspends : Expr → Bool
  | .wait _ | .inspect .. => true
  | .chain p _ | .discard p => p.suspends
  | _ => false

def Code.suspends : Code → Bool
  | .seq a b | .attempt a _ b => a.suspends || b.suspends
  | .observe _ x y => x.suspends || y.suspends
  | .branch x a b => x.suspends || a.suspends || b.suspends
  | .declare _ (some x) | .expr x | .assign _ x => x.suspends
  | _ => false

structure Names where
  vars : List String := []
  functions : List (String × Datum) := []
  handlers : List String := []

-- All var bindings are module-scoped, including those in an arm of
-- a conditional or a try block. A function must be at top level.
def Code.collect : Code → Names → Names
  | .declare x _, s => {s with vars := x :: s.vars}
  | .function x v, s => {s with functions := (x,v) :: s.functions}
  | .seq a b, s | .branch _ a b, s => b.collect (a.collect s)
  | .attempt a x b, s => b.collect (a.collect {s with handlers := x :: s.handlers})
  | _, s => s

def Names.declared (s : Names) := s.vars ++ s.functions.map Prod.fst

-- Disallow shadowing between scopes. Repeated catch names in disjoint
-- scopes are permitted. Closures may only capture module bindings.
def Names.valid (s : Names) : Bool :=
  decide s.declared.Nodup && s.handlers.all (fun x => !s.declared.contains x)

def Code.valid (c : Code) := c.suspends && (c.collect {}).valid

end JsProof.Test262.ModuleAsync
