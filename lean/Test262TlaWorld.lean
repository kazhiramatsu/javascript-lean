import Test262TlaSyntax
import Test262TlaQueue

/-!
A fresh module environment, native promises and disjoint allocation
identities. Unsupported references and writes fail closed. Abrupt results
from modeled throws and await rejections use an explicit outcome.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Values

abbrev V := Async.Value
abbrev Outcome := Async.Outcome
abbrev undef : V := .scalar .undef
abbrev normal : Outcome := .fulfilled undef

inductive Entity where
  | fresh (kind : Fresh)
  | factory
  | prototype (parent : Option Nat)
  | base (prototype : Nat)
  | derived (constructorParent prototype : Nat)
  | iteratorResult (value : V) (done : Bool)
  deriving Repr, DecidableEq

structure Cell where
  name : String
  kind : Decl
  current : Option V
  deriving Repr

abbrev Env := List Cell

def lookup (x : String) : Env → Option V
  | [] => none
  | c :: rest => if x = c.name then c.current else lookup x rest

-- The first matching cell determines both the value and writability.
-- An uninitialized cell stops lookup even if an outer name exists.
def write (init : Bool) (x : String) (v : V) : Env → Option Env
  | [] => none
  | c :: rest =>
    if x = c.name then do
      if init then guard c.current.isNone
      else guard (c.current.isSome && c.kind != .immutable)
      return {c with current := some v}::rest
    else do return c :: (← write init x v rest)

structure World where
  clock : Clock
  env : Env := []
  next : Nat := 0
  heap : List (Nat × Entity) := []
  deriving Repr

def World.allocate (w : World) (obj : Entity) : Nat × World :=
  (w.next,{w with next := w.next+1, heap := (w.next,obj)::w.heap})

def World.ref (w : World) (obj : Entity) : V × World :=
  let (id,next) := w.allocate obj
  (.object id,next)

def find (id : Nat) : List (Nat × Entity) → Option Entity
  | [] => none
  | (key,obj)::rest => if id = key then some obj else find id rest

def World.atRef (w : World) : V → Option Entity
  | .object id => find id w.heap
  | _ => none

def World.bind (w : World) (init : Bool) (x : String) (v : V) : Option World := do
  let env ← write init x v w.env
  return {w with env}

def World.enter (w : World) (x : String) (v : Option V) : World :=
  {w with env := ⟨x,.mutable,v⟩ :: w.env}

def World.exit (w : World) : Option World := do
  let _ :: rest := w.env | none
  return {w with env := rest}

def reserve (w : World) : List (String × Decl) → World
  | [] => w
  | (x,.factory) :: rest =>
    let (f,w) := w.ref .factory
    reserve {w with env := ⟨x,.factory,some f⟩::w.env} rest
  | (x,k) :: rest => reserve {w with env := ⟨x,k,none⟩::w.env} rest

def instantiate (s : Scope) : Option World := do
  let clock ← beginModule
  let env := s.variables.map (fun x => Cell.mk x .variable (some undef))
  return reserve {clock,env} s.lexical

-- No effects can alter the prototype on a just-created base function.
-- The two inheritance links target the constructor and its prototype
-- respectively. No instance is created by this class declaration.
def heritage (w : World) (f : V) : Option (V × World) := do
  let .factory ← w.atRef f | none
  let (baseProto,w) := w.allocate (.prototype none)
  let (base,w) := w.allocate (.base baseProto)
  let (proto,w) := w.allocate (.prototype (some baseProto))
  return w.ref (.derived base proto)

def operand (w : World) : Operand → Option (V × World)
  | .constant v => some (.scalar v,w)
  | .receiver => some (undef,w)
  | .name x => do return (← lookup x w.env,w)
  | .allocate k => some (w.ref (.fresh k))
  | .promise bad v => do
    let result := if bad then Async.Outcome.rejected (.scalar v) else .fulfilled (.scalar v)
    let (id,engine) ← issued w.clock.engine result
    return (.promise id,{w with clock := {w.clock with engine}})

def evaluate (w : World) (e : Expr) : Option (Outcome × World) := do
  let (v,w) ← operand w e.operand
  let (r,c) ← nested w.clock v e.depth
  return (r,{w with clock := c})

def typeName (w : World) : V → String
  | .scalar .undef => "undefined"
  | .scalar (.number _) => "number"
  | .scalar (.big _) => "bigint"
  | .scalar (.flag _) => "boolean"
  | .scalar (.text _) => "string"
  | v => match w.atRef v with
    | some (.fresh .function) | some .factory | some (.base _) | some (.derived _ _) => "function"
    | _ => "object"

def unary (w : World) (v : V) : Prefix → V
  | .ignore => v
  | .discard => undef
  | .typeOf => .scalar (.text ((bytes (typeName w v)).map Char.toNat))

end JsProof.Test262.ModuleAwait
