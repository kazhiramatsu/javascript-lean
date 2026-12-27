import Test262CompoundEnvRead

/-!
Closed lexical chain for x. A frame cell and an ordinary object's x
are different owners. ReferenceError objects have a fresh identity
and a prototype carrying the constructor used by assert.throws.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnv
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound (Operator Binary)
open Objects.Compound.Env (Record Context)

def x : Text := GeneratorMeta.ascii "x"
def property : Key := .string x

def initial : World := (ObjectBox.generated ObjectBox.initial .undef).2
def ctor : ObjectId := ObjectBox.initial.nodes.length

def referenceError (h : World) : V × World :=
  let (i,t) := h.allocate {prototype := some (ctor+1)}
  (.object i,t)

def referenceMatch (h : World) (v : V) : Bool :=
  match v with
  | .object i => decide (ObjectBox.read h i (key "constructor") = some (.object ctor))
  | _ => false

def load (h : World) : Nat → Option V
  | 0 => ObjectBox.lookup h "outer"
  | 1 => ObjectBox.lookup h "inner"
  | _ => none

def store (h : World) (i : Nat) (v : V) : Option (Outcome State Unit) := do
  guard (load h i).isSome
  if i = 0 then return (.normal (),put h "outer" v)
  if i = 1 then return (.normal (),put h "inner" v)
  none

def unsupported : Calls State := fun _ _ _ h => (.throwValue .undef,h)

def deleteGetter (getter receiver : ObjectId) (old : V) (target : ObjectId)
    (self : V) (args : List V) (h : World) : Option (Outcome State V) := do
  guard (getter == target && decide (self = .object receiver) && args.isEmpty)
  let o ← h.node receiver
  let .accessor (some i) none _ true ← o.own property | none
  guard (i == getter)
  return (.normal old,h.setNode receiver (o.erase property))

def callback (getter receiver : ObjectId) (old : V) : Calls State :=
  fun target self args h =>
    (deleteGetter getter receiver old target self args h).getD (.throwValue .undef,h)

def context (strict : Bool) (call : Calls State) : Context State where
  name := x
  strict := strict
  unscopables := 12
  calls := call
  load := load
  store := store
  referenceError := referenceError

def objectX (h : World) (d : Descriptor) : ObjectId × World :=
  h.allocate {prototype := some ObjectBox.Brand.ordinary.prototype, properties := [(property,d)]}

def create (h : World) (withScope : Bool) : ObjectId × ObjectId × World :=
  let getter := h.nodes.length
  let t := (ObjectBox.generated h .undef).2
  let (obj,last) := objectX t (.accessor (some getter) none withScope true)
  (getter,obj,last)

def Outer.make (value : V) : Outer → Record × World
  | .local => (.frame 0,put initial "outer" value)
  | .global =>
    let (owner,h) := objectX initial (.data value true true false)
    (.object owner false,h)
  | .nested =>
    let (owner,h) := objectX initial (.fresh value)
    (.object owner true,h)

def Outer.finish (h : World) : Record → Option V
  | .frame i => load h i
  | .object i _ => ObjectBox.read h i property

def rhs (v : V) (h : World) (_ : Option Text) : Option (Outcome State V) :=
  some (.normal v,h)

def applyOp (h : World) (op : Binary) (left right : V) :=
  Compound.calculate op h left right

def increment (h : World) : Option World := do
  let .primitive (.number count) ← ObjectBox.lookup h "count" | none
  let value ← Compound.ArithmeticNumber.sum count (.ofNat 1)
  return put h "count" (.primitive (.number value))

-- Non-strict direct eval with fresh x and no intervening lexical
-- declaration. Then evaluate the second operand of the comma expression.
def evalRhs (source : Text) (value : V) (h : World) (_ : Option Text) :
    Option (Outcome State V) := do
  let initializer ← Read.inner source
  guard (load h 1).isNone
  let localEnv := put h "inner" .undef
  let (.normal (),t) ← store localEnv 1 initializer | none
  return (.normal value,t)

def readReturned (h : World) : Option V := do
  let c := context false unsupported
  let (.normal ref,t) ← Objects.Compound.Env.resolve c h [.frame 1,.frame 0] | none
  let (.normal (_,v),_) ← Objects.Compound.Env.read c t ref | none
  return v
end JsProof.Test262.CompoundEnv
