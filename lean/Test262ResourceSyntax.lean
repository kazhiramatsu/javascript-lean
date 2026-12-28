import Test262ResourceRealm
import Test262PromiseMethodLex
import Test262ProxyCallTerms
import ObjectPrototypeWalk

/-! A straight-line Script with global var declarations. Identifiers
for user bindings are disjoint from all reachable intrinsic names.
Empty closures are values. Their effects are not assumed if invoked. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace JsProof.Test262.ResourceStack
open Objects
open GeneratorMeta (V key ascii num flag str)

def familyOf : String → Option Family
  | "DisposableStack" => some .sync
  | "AsyncDisposableStack" => some .async
  | _ => none

def disposeSymbol : Family → String
  | .sync => "dispose"
  | .async => "asyncDispose"

inductive Scalar where
  | literal (v : V)
  | variableRef (s : String)
  | symbol
  | arrow (async : Bool)
  deriving Repr, Lean.ToExpr

inductive Arg where
  | scalar (x : Scalar)
  | empty
  | resource (hook : Family) (value : Scalar)
  deriving Repr, Lean.ToExpr

inductive Method where
  | dispose | move
  | use (value : Arg)
  | adopt (value fn : Arg)
  | defer (fn : Arg)
  deriving Repr, Lean.ToExpr

def Method.target (k : Family) : Method → String × ObjectId
  | .dispose => (k.dispose,6)
  | .move => ("move",7)
  | .use _ => ("use",8)
  | .defer _ => ("defer",9)
  | .adopt .. => ("adopt",10)

inductive Expr where
  | arg (v : Arg)
  | field (source : String)
  | invoke (source : String) (op : Method)
  | extensible (source : String)
  | promiseProto (source : String)
  deriving Repr, Lean.ToExpr

inductive Expected where
  | scalar (v : Scalar)
  | promiseProto
  deriving Repr, Lean.ToExpr

deriving instance Lean.ToExpr for Resources.Failure

inductive Command where
  | bind (dest : String) (rhs : Expr)
  | discard (source : String) (op : Method)
  | same (expr : Expr) (expected : Expected)
  | throws (source : String) (op : Method) (err : Resources.Failure)
  | distinct (a b : String)
  | instance (source : String)
  deriving Repr, Lean.ToExpr

def Command.binding : Command → Option String
  | .bind s _ => some s
  | _ => none

structure Program where
  family : Family
  name : String
  body : List Command
  deriving Repr, Lean.ToExpr

def Program.names (p : Program) := p.name :: p.body.filterMap Command.binding
abbrev Tokens := Runtime.Tokens
def lexAll := PromiseMethod.lexAll

namespace Read
open ProtoRealm.Read (take word Reader)
open ProxyOrigin.Read (sameLine)

/-- A fixed vocabulary keeps the Script environment ordinary and
excludes newly-created functions shadowing a global helper. -/
def ident (s : String) := ["stack","stack1","stack2","wasDisposed","isDisposed",
  "resource","resource1","resource2","s"].contains s

def refName (ts : Tokens) : Option (String × Tokens) := do
  let (s,t) ← word ts
  guard (ident s)
  return (s,t)

def arrow (ts : Tokens) : Option (Scalar × Tokens) := do
  let a := take [.word "async"] ts
  let t := a.getD ts
  if a.isSome then sameLine t
  let t ← (take [.word "_"] t <|> take [.lp,.rp] t)
  sameLine t
  return (.arrow a.isSome,← take [.arrow,.lc,.rc] t)

def scalar (ts : Tokens) : Option (Scalar × Tokens) := do
  if let some t := take [.word "Symbol",.lp,.rp] ts then return (.symbol,t)
  if let some (v,t) := arrow ts then return (v,t)
  match ts with
  | ⟨.number 1,_⟩::t => return (.literal (num 1),t)
  | ⟨.str text,_⟩::t => return (.literal (.primitive (.text text)),t)
  | ⟨.word "null",_⟩::t => return (.literal (.primitive .null),t)
  | ⟨.word "undefined",_⟩::t => return (.literal .undef,t)
  | ⟨.word "true",_⟩::t => return (.literal (flag true),t)
  | ⟨.word "false",_⟩::t => return (.literal (flag false),t)
  | _ =>
    let (x,t) ← refName ts
    return (.variableRef x,t)

def arg (ts : Tokens) : Option (Arg × Tokens) := do
  if let some (x,t) := scalar ts then return (.scalar x,t)
  let t ← take [.lc] ts
  if let some rest := take [.rc] t then return (.empty,rest)
  let a := take [.word "async"] t
  let t := a.getD t
  if a.isSome then sameLine t
  let (name,t) ← word (← take [.lb,.word "Symbol",.dot] t)
  let hook ← if name = "dispose" then some Resources.Kind.sync
    else if name = "asyncDispose" then some Resources.Kind.async else none
  let t ← take [.rb] t
  if let some rest := take [.lp,.rp,.lc,.rc,.rc] t then
    return (.resource hook (.arrow a.isSome),rest)
  guard a.isNone
  let (x,t) ← scalar (← take [.colon] t)
  return (.resource hook x,← take [.rc] t)

end Read
end JsProof.Test262.ResourceStack
