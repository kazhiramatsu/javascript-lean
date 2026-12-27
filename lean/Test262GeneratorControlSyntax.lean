import Test262GeneratorControlFlow
import Test262YieldDelegateProgram

/-!
Synchronous generator, constructor and driver syntax. A catch parameter is lexical throughout its block. A pending property reference in an assignment is captured before the right-hand yield.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

abbrev Tokens := YieldDelegate.Tokens
abbrev Reader := YieldDelegate.Reader
abbrev Kind := YieldDelegate.Kind
abbrev lexAll := YieldDelegate.lexAll
abbrev units := YieldDelegate.units

inductive Expr where
  | atom (a : YieldDelegate.Atom)
  | construct (ctor : String)
  deriving Repr, Lean.ToExpr

def undef := Expr.atom (.value .undef)

structure Send where
  target : String
  method : Method
  input : Expr
  deriving Repr, Lean.ToExpr

inductive Statement where
  | count (name : String) (amount : Nat)
  | pause (value : Expr)
  | assignYield (base key : String) (value : Expr)
  | call (send : Send)
  | raise (reason : Expr)
  | leave (result : Expr)
  deriving Repr, Lean.ToExpr

inductive Block where
  | done
  | act (op : Statement) (tail : Block)
  | attempt (body : Block) (parameter : Option String) (handler cleanup tail : Block)
  deriving Repr, Lean.ToExpr

inductive Initial where
  | value (x : Expr)
  | object (fields : List (String × Datum))
  | start (name : String)
  deriving Repr, Lean.ToExpr

inductive Target where
  | ignore
  | save (declare : Bool) (name : String) (project : Bool)
  | check (ctor : String)
  deriving Repr, Lean.ToExpr

inductive Term where
  | atom (a : YieldDelegate.Atom)
  | kind (name : String)
  | field (base key : String)
  deriving Repr, Lean.ToExpr

inductive Command where
  | ctor (name : String)
  | generator (name : String) (body : Block)
  | reserve (names : List String)
  | set (declare : Bool) (name : String) (init : Initial)
  | ask (target : Target) (req : Send)
  | same (a b : Term)
  deriving Repr, Lean.ToExpr

structure Program where
  commands : List Command
  deriving Repr, Lean.ToExpr

abbrev Scope := List (String × V)

inductive Op where
  | eval (scope : Scope) (value : Expr)
  | count (scope : Scope) (name : String) (amount : Nat)
  | reference (scope : Scope) (base key : String)
  | write (base : V) (key : String) (value : V)
  | reenter (scope : Scope) (target : String) (request : Request)
  deriving Repr

def resumeAssignment (base : V) (key : String) (q : Request) : Flow Op :=
  match q.method with
  | .next => .perform (.write base key q.value) (fun _ => .stop .normal)
  | _ => .stop (injected q)

def Statement.compile (env : Scope) : Statement → Flow Op
  | .count name amount => .perform (.count env name amount) fun _ => .stop .normal
  | .pause value => .perform (.eval env value) Flow.yieldValue
  | .assignYield base key value =>
    .perform (.reference env base key) fun receiver =>
      .perform (.eval env value) fun v =>
        .pause v (resumeAssignment receiver key)
  | .call send =>
    .perform (.eval env send.input) fun v =>
      .perform (.reenter env send.target ⟨send.method,v⟩) fun e => .stop (.thrown e)
  | .raise e => .perform (.eval env e) fun v => .stop (.thrown v)
  | .leave e => .perform (.eval env e) fun v => .stop (.returned v)

def Block.compile (env : Scope) : Block → Flow Op
  | .done => .stop .normal
  | .act op rest => (op.compile env).followedBy (rest.compile env)
  | .attempt body param caught cleanup rest =>
    let handler := param.map fun x => fun v => caught.compile ((x,v) :: env)
    let guarded := (body.compile env).protect handler (cleanup.compile env)
    guarded.followedBy (rest.compile env)
end JsProof.Test262.GeneratorControl
