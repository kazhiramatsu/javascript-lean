import Test262YieldDelegateSyntax
import ObjectDefineOwn
import ObjectArguments
import Test262CallbackValue

/-!
State contains ECMAScript descriptors, variable bindings and private tags for behavior. The only projected ordinary keys have no properties on unmodified Object.prototype. The callback subset never mutates a formal or an arguments slot.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

def Field.key : Field → Key
  | .iterator => .symbol 0
  | .next => .string (units "next")
  | .leave => .string (units "return")
  | .raise => .string (units "throw")
  | .done => .string (units "done")
  | .value => .string (units "value")

inductive Status where
  | start | waiting (record : Record) | completed
  deriving Repr

inductive Role where
  | literal
  | callback (code : Code)
  | factory (code : Factory)
  | args
  | testError
  | failure (fault : Fault)
  | collection (items : List V)
  | iterator (items : List V)
  | sequence (items : List V)
  | makeIterator
  | advance
  | generator (status : Status)
  deriving Repr

def Role.callable : Role → Bool
  | .callback _ | .factory _ | .makeIterator | .advance => true
  | _ => false

structure Call where
  receiver : ObjectId
  args : List V
  deriving Repr

structure Memory where
  heap : Heap Unit := {nodes := [{},{},{}], extra := ()}
  roles : List (ObjectId × Role) := []
  vars : List (String × V)
  generator : Generator
  calls : List Call := []
  deriving Repr

def ordinary : Object := {prototype := some 0}

def Memory.role (h : Memory) (i : ObjectId) : Option Role :=
  (h.roles.find? fun p => p.1 == i).map Prod.snd

def Memory.bind (h : Memory) (i : ObjectId) (role : Role) : Memory :=
  {h with roles := (i,role) :: h.roles}

def Memory.alloc (h : Memory) (role : Role) (o := ordinary) : ObjectId × Memory :=
  let (i,t) := h.heap.allocate o
  (i,{h with heap := t, roles := (i,role) :: h.roles})

def Memory.record (h : Memory) (receiver : ObjectId) (args : List V) : Memory :=
  {h with calls := ⟨receiver,args⟩ :: h.calls}

def Memory.lookup (h : Memory) (name : String) : Option V :=
  (h.vars.find? fun p => p.1 == name).map Prod.snd

def Memory.reference (h : Memory) (name : String) : Option ObjectId := do
  let .object i ← h.lookup name | none
  return i

def Memory.set (h : Memory) (name : String) (v : V) : Option Memory := do
  guard (h.lookup name).isSome
  return {h with vars := h.vars.map fun p => if p.1 == name then (name,v) else p}

def Memory.put (h : Memory) (i : ObjectId) (o : Object) : Memory :=
  {h with heap := h.heap.setNode i o}

def Memory.extend (h : Memory) (i : ObjectId) (k : Field)
    (d : Objects.Properties.Fields) : Option Memory := do
  let .literal ← h.role i | none
  let o ← h.heap.node i
  guard (o.own k.key).isNone
  let after ← Objects.Properties.define o k.key d
  return h.put i after

def Memory.getter (h : Memory) (i : ObjectId) (k : Field) (code : Code) : Option Memory := do
  let (j,h) := h.alloc (.callback code)
  h.extend i k {getter := some (some j)}

def Memory.factory (h : Memory) (i : ObjectId) (code : Factory) : Option Memory := do
  let (j,h) := h.alloc (.factory code)
  h.extend i .iterator {value := some (.object j), writable := some true, configurable := some true, enumerable := some true}

def Memory.update (h : Memory) (i : ObjectId) (flag : Bool) : Option Memory := do
  let .literal ← h.role i | none
  let o ← h.heap.node i
  let some (.data _ true _ _) := o.own Field.done.key | none
  let after ← Objects.Properties.define o Field.done.key {value := some (.primitive (.flag flag))}
  return h.put i after

def resultObject (v : V) (done : Bool) : Object :=
  (ordinary.put Field.value.key (.fresh v)).put Field.done.key (.fresh (.primitive (.flag done)))

def Memory.result (h : Memory) (v : V) (done : Bool) : V × Memory :=
  let (i,h) := h.alloc .literal (resultObject v done)
  (.object i,h)

structure Frame where
  localBinding : Option (String × V) := none
  receiver : Option ObjectId := none
  arguments : Option ObjectId := none
  deriving Repr

def Frame.owns (f : Frame) (x : String) : Bool :=
  f.localBinding.any fun p => p.1 == x

def Frame.lookup (f : Frame) (h : Memory) (x : String) : Option V :=
  match f.localBinding with
  | some (y,v) => if x == y then some v else h.lookup x
  | none => h.lookup x

def Atom.eval (f : Frame) (h : Memory) : Atom → Option V
  | .value d => some (.primitive d)
  | .name x => f.lookup h x

def Rhs.eval (f : Frame) (h : Memory) : Rhs → Option V
  | .atom r => r.eval f h
  | .receiver => f.receiver.map Objects.Value.object
  | .args => f.arguments.map Objects.Value.object

def Effect.apply (f : Frame) (h : Memory) : Effect → Option Memory
  | .count x => do
    guard (!f.owns x)
    let .primitive (.number n) ← h.lookup x | none
    let v ← CallbackScripts.exactAdd n (.ofNat 1)
    h.set x (.primitive (.number v))
  | .assign x r => do
    guard (!f.owns x)
    h.set x (← r.eval f h)

def effects (f : Frame) : Memory → List Effect → Option Memory
  | h,[] => some h
  | h,e :: es => do effects f (← e.apply f h) es

def fieldsObject (f : Frame) (h : Memory) : Object → Fields → Option Object
  | o,[] => some o
  | o,(k,a) :: tail => do
    guard (o.own k.key).isNone
    fieldsObject f h (o.put k.key (.fresh (← a.eval f h))) tail

def Memory.fields (h : Memory) (f : Frame) (vs : Fields) : Option (V × Memory) := do
  let (i,h) := h.alloc .literal (← fieldsObject f h ordinary vs)
  return (.object i,h)

def Memory.collect : Memory → List Fields → Option (List V × Memory)
  | h,[] => some ([],h)
  | h,vs :: rest => do
    let (v,t) ← h.fields {} vs
    let (xs,r) ← t.collect rest
    return (v :: xs,r)

def Member.install (h : Memory) (o : Object) : Member → Option (Object × Memory)
  | .data k a => do return (o.put k.key (.fresh (← a.eval {} h)),h)
  | .method k code =>
    let (j,t) := h.alloc (.callback code)
    some (o.put k.key (.fresh (.object j)),t)
  | .getter k code =>
    let (j,t) := h.alloc (.callback code)
    some (o.put k.key (.accessor (some j) none true true),t)

def members : Memory → Object → Literal → Option (Object × Memory)
  | h,o,[] => some (o,h)
  | h,o,m :: ms => do
    guard (o.own m.key.key).isNone
    let (o,t) ← m.install h o
    members t o ms

def Memory.literal (h : Memory) (items : Literal) : Option (ObjectId × Memory) := do
  let (o,h) ← members h ordinary items
  return h.alloc .literal o
end JsProof.Test262.YieldDelegate
