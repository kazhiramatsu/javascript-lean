import Test262GeneratorControlSyntax
import Test262CallbackValue
import ObjectDefineOwn

/-!
Ordinary writable properties, effectful counters and exception identities. The catch environment is explicit and separate from the mutable global bindings. A self-resume attempt is admitted only when the target resolves to the currently executing generator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorControl
open Values Objects

def key (name : String) : Key := .string (units name)

def find : Scope → String → Option V
  | [],_ => none
  | (name,v) :: xs,x => if name == x then some v else find xs x

structure Memory where
  heap : Heap Unit := {extra := ()}
  vars : Scope
  plain : List ObjectId := []
  failures : List (ObjectId × String) := []
  generator : String
  body : Block
  constructors : List String
  active : Option ObjectId := none
  deriving Repr

def Memory.lookup (h : Memory) (scope : Scope) (x : String) : Option V :=
  match find scope x with
  | some v => some v
  | none => find h.vars x

def Memory.set (h : Memory) (x : String) (v : V) : Option Memory := do
  guard (find h.vars x).isSome
  return {h with vars := h.vars.map fun p => if p.1 == x then (x,v) else p}

def Memory.alloc (h : Memory) (o : Object) : ObjectId × Memory :=
  let (i,t) := h.heap.allocate o
  (i,{h with heap := t})

def Memory.object (h : Memory) (o : Object) : ObjectId × Memory :=
  let (i,t) := h.alloc o
  (i,{t with plain := i :: t.plain})

def Memory.error (h : Memory) (ctor : String) : V × Memory :=
  let (i,t) := h.alloc {}
  (.object i,{t with failures := (i,ctor) :: t.failures})

def Memory.hasCtor (h : Memory) (x : String) : Bool :=
  x == "Error" || x == "TypeError" || x == "Test262Error" || h.constructors.contains x

def Memory.caught (h : Memory) (v : V) (expected : String) : Bool :=
  match v with
  | .object i => h.hasCtor expected &&
      (h.failures.find? fun e => e.1 == i).any fun e => e.2 == expected
  | _ => false

def Memory.sameGenerator (h : Memory) (env : Scope) (x : String) : Bool :=
  match h.active,h.lookup env x with
  | some i,some (.object j) => i == j
  | _,_ => false

def Memory.atom (h : Memory) (env : Scope) : YieldDelegate.Atom → Option V
  | .value d => some (.primitive d)
  | .name x => h.lookup env x

def Expr.eval (h : Memory) (env : Scope) : Expr → Option (V × Memory)
  | .atom a => do return (← h.atom env a,h)
  | .construct ctor => do
    guard (h.hasCtor ctor && (find env ctor).isNone)
    return h.error ctor

def properties : Object → List (String × Datum) → Object
  | o,[] => o
  | o,(k,v) :: tail => properties (o.put (key k) (.fresh (.primitive v))) tail

def Memory.read (h : Memory) (i : ObjectId) (k : String) : Option V := do
  guard (h.plain.contains i)
  let o ← h.heap.node i
  let .data v .. ← o.own (key k) | none
  return v

def Memory.write (h : Memory) (i : ObjectId) (k : String) (v : V) : Option Memory := do
  guard (h.plain.contains i)
  let o ← h.heap.node i
  let .data _ true _ _ ← o.own (key k) | none
  let next ← Objects.Properties.define o (key k) {value := some v}
  return {h with heap := h.heap.setNode i next}

def host : Host Op Memory
  | h,.eval scope value => value.eval h scope
  | h,.count scope name amount => do
    guard (find scope name).isNone
    let .primitive (.number old) ← h.lookup scope name | none
    let value ← CallbackScripts.exactAdd old (.ofNat amount)
    return (.undef,← h.set name (.primitive (.number value)))
  | h,.reference scope base property => do
    let .object i ← h.lookup scope base | none
    let _ ← h.read i property
    return (.object i,h)
  | h,.write base property value => do
    let .object i := base | none
    return (.undef,← h.write i property value)
  | h,.reenter scope target _ => do
    guard (h.sameGenerator scope target)
    return h.error "TypeError"

def Initial.eval (h : Memory) : Initial → Option (V × Memory)
  | .value v => v.eval h []
  | .object xs =>
    let (i,t) := h.object (properties {} xs)
    some (.object i,t)
  | .start name => do
    guard (h.active.isNone && name == h.generator)
    let (i,t) := h.alloc {}
    return (.object i,{t with active := some i})

def kind : V → String
  | .symbol _ => "symbol"
  | .object _ | .primitive .null => "object"
  | .primitive .undef => "undefined"
  | .primitive (.flag _) => "boolean"
  | .primitive (.text _) => "string"
  | .primitive (.number _) => "number"
  | .primitive (.big _) => "bigint"

def Term.eval (h : Memory) : Term → Option V
  | .atom a => h.atom [] a
  | .kind name => do return (.primitive (.text (units (GeneratorControl.kind (← h.lookup [] name)))))
  | .field name k => do
    let .object i ← h.lookup [] name | none
    h.read i k

def Command.names : Command → List String
  | .reserve xs => xs
  | .set true x _ | .ask (.save true x _) _ => [x]
  | _ => []

def Command.ctorName : Command → Option String
  | .ctor x => some x
  | _ => none

def Command.definition : Command → Option (String × Block)
  | .generator name body => some (name,body)
  | _ => none

def Program.initial (p : Program) : Option Memory := do
  let [(name,body)] := p.commands.filterMap Command.definition | none
  let ctors := p.commands.filterMap Command.ctorName
  let names := p.commands.flatMap Command.names
  guard (YieldDelegate.Read.distinct (name :: ctors ++ names))
  return {generator := name,body,constructors := ctors,vars := names.map fun x => (x,.undef)}
end JsProof.Test262.GeneratorControl
