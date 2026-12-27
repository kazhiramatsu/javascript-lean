import Test262TlaLex
import ValueDomain
import Test262ModuleSyntax

/-!
Static declarations and exports use the same Module Record checks as
the linker. The syntax retains unreachable arms and updates. All loops
have an explicit terminal break. A throw may leave before that break.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Values

inductive Fresh where
  | array | plain | method (key : String) | regexp (digit : Char) | function
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Operand where
  | constant (v : Datum)
  | receiver
  | name (x : String)
  | allocate (kind : Fresh)
  | promise (rejected : Bool) (v : Datum)
  deriving Repr, Lean.ToExpr

structure Expr where
  depth : Nat
  operand : Operand
  deriving Repr, Lean.ToExpr

inductive Decl where
  | variable | mutable | immutable | factory | derived
  deriving DecidableEq, Repr, Lean.ToExpr

inductive LoopHead where
  | ref (x : String)
  | variable (x : String)
  | lexical (x : String)
  deriving Repr, Lean.ToExpr

def LoopHead.name : LoopHead → String
  | .ref x | .variable x | .lexical x => x

inductive Iteration where
  | keys | values | asynchronous
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Prefix where
  | ignore | typeOf | discard
  deriving Repr, Lean.ToExpr

inductive Init where
  | absent
  | direct (value : Expr)
  | missingProperty (value : Expr)
  deriving Repr, Lean.ToExpr

inductive Code where
  | empty
  | seq (a b : Code)
  | eval (op : Prefix) (value : Expr)
  | observe (equal : Bool) (left right : Expr)
  | raise (value : Expr)
  | declare (kind : Decl) (x : String) (init : Init)
  | publish (x external : String)
  | derive (x factory : String) (arg : Expr)
  | branch (test : Expr) (yes no : Code)
  | attempt (body : Code) (catchName : Option String) (handler finalizer : Code)
  | loop (init : Code) (localName : Option String) (test : Expr)
      (update : Option Expr) (body : Code)
  | each (kind : Iteration) (target : LoopHead) (source : Expr) (body : Code)
  deriving Repr, Lean.ToExpr

abbrev Program := Code

def Expr.awaits (e : Expr) : Bool := e.depth != 0

def Code.awaits : Code → Bool
  | .empty | .publish .. | .declare _ _ .absent => false
  | .eval _ e | .raise e | .derive _ _ e | .declare _ _ (.direct e)
  | .declare _ _ (.missingProperty e) => e.awaits
  | .seq a b => a.awaits || b.awaits
  | .observe _ a b => a.awaits || b.awaits
  | .branch e yes no => e.awaits || yes.awaits || no.awaits
  | .attempt b _ h f => b.awaits || h.awaits || f.awaits
  | .loop init _ test update body =>
    init.awaits || test.awaits || update.any Expr.awaits || body.awaits
  | .each k _ e b => k == .asynchronous || e.awaits || b.awaits

structure Scope where
  variables : List String := []
  lexical : List (String × Decl) := []
  exports : List (String × String) := []
  deriving Repr

def Scope.add (s : Scope) (x : String) (kind : Decl) : Scope :=
  match kind with
  | .variable => if s.variables.contains x then s else {s with variables := x::s.variables}
  | _ => {s with lexical := (x,kind)::s.lexical}

-- The parser only admits lexical declarations at top level or in a
-- loop head. var declarations in a loop still belong to the module.
def Code.collect : Code → Scope → Scope
  | .declare k x _, s => s.add x k
  | .derive x _ _, s => s.add x .derived
  | .publish x y, s => {s with exports := (y,x)::s.exports}
  | .seq a b, s => b.collect (a.collect s)
  | .branch _ yes no, s => no.collect (yes.collect s)
  | .attempt b _ h f, s => f.collect (h.collect (b.collect s))
  | .loop init _ _ _ b, s => b.collect (init.collect s)
  | .each _ (.variable x) _ b, s => b.collect (s.add x .variable)
  | .each _ _ _ b, s => b.collect s
  | _, s => s

def Scope.record (s : Scope) : Modules.Record :=
  Modules.record (((s.variables ++ s.lexical.map Prod.fst).map
    fun x => Modules.Item.declaration x .unsupported) ++
    (s.exports.map fun (external,x) => Modules.Item.publish external x))

def Code.record (p : Code) := (p.collect {}).record

def Code.valid (p : Code) := p.awaits && Modules.admissible p.record

end JsProof.Test262.ModuleAwait
