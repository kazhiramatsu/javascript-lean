import Test262GeneratorMetaDynamic

/-!
ECMA-262 2025 §§27.3, 27.5.1. The graph stores actual ordinary
descriptors and prototype links. Capabilities and suspended activations
are separate internal slots. Only positive reads of modeled data
properties can succeed on a partially represented intrinsic.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorMeta
open Values Objects

def Method.id : Method → ObjectId
  | .next => 7
  | .leave => 8
  | .raise => 9

def Method.entry (m : Method) : Properties.Method :=
  ⟨["%GeneratorPrototype%"],m.name,m.name,1⟩

def objectProto := 0
def functionProto := 1
def iteratorProto := 2
def functionCtor := 3
def generatorCtor := 4
def generatorBase := 5
def generatorProto := 6
def throwTypeError := 10

def hidden (x : String) (v : V) (w := false) (c := true) : Key × Descriptor :=
  (key x,.data v w false c)

def metadata (name : String) (arity : Nat) : List (Key × Descriptor) :=
  [hidden "length" (num arity), hidden "name" (str name)]

def link (id : ObjectId) (w : Bool) (c := false) :=
  hidden "prototype" (.object id) w c

def fn (base : ObjectId) (name : String) (arity : Nat)
    (extra : List (Key × Descriptor) := []) : Object :=
  { prototype := some base, properties := metadata name arity ++ extra }

def methodSlot (m : Method) := hidden m.name (.object m.id) true
def methodObject (m : Method) := fn functionProto m.name 1

def poison : Descriptor := .accessor (some throwTypeError) (some throwTypeError) false true
def tagged (title : String) : Key × Descriptor := (tag,.data (str title) false false true)

def intrinsicHeap : Store :=
  { extra := ()
    nodes := [
      {},
      fn objectProto "" 0 [hidden "constructor" (.object functionCtor) true,
        (key "caller",poison),(key "arguments",poison)],
      {prototype := some objectProto},
      fn functionProto "Function" 1 [link functionProto false],
      fn functionCtor "GeneratorFunction" 1 [link generatorBase false],
      {prototype := some functionProto, properties := [
        hidden "constructor" (.object generatorCtor),link generatorProto false true,
        tagged "GeneratorFunction"]},
      {prototype := some iteratorProto, properties := [
        hidden "constructor" (.object generatorBase),
        methodSlot .next,methodSlot .leave,methodSlot .raise,tagged "Generator"]},
      methodObject .next,methodObject .leave,methodObject .raise,
      {prototype := some functionProto, extensible := false} ] }

structure Frame where
  code : Code
  receiver : Option ObjectId
  args : List Datum
  deriving Repr

inductive Status where
  | start (frame : Frame) | suspended | done
  deriving Repr

inductive Role where
  | partialObject | plain | ordinary | method | generator (code : Code)
  | instanceProto | iterator (state : Status) | request (m : Method)
  | builtIn | restricted | ctor | generatorCtor | names
  deriving Repr

def Role.callable : Role → Bool
  | .generator _ | .ordinary | .method | .request _ | .builtIn | .restricted |
      .ctor | .generatorCtor => true
  | _ => false

def Role.constructible : Role → Bool
  | .ordinary | .ctor | .generatorCtor => true
  | _ => false

def Role.status : Role → Option Status
  | .iterator s => some s
  | _ => none

def intrinsicRole : ObjectId → Role
  | 1 => .builtIn
  | 3 => .ctor
  | 4 => .generatorCtor
  | 5 | 6 => .plain
  | 7 => .request .next
  | 8 => .request .leave
  | 9 => .request .raise
  | 10 => .restricted
  | _ => .partialObject

abbrev Env := List (String × V)

structure World where
  helpers : Helpers
  heap : Store := intrinsicHeap
  slots : List (ObjectId × Role) := []
  vars : Env := []
  symbol : Nat := 1
  deriving Repr

def slot (id : ObjectId) : List (ObjectId × Role) → Role
  | [] => intrinsicRole id
  | (j,r)::rs => if id = j then r else slot id rs

def World.role (h : World) (i : ObjectId) := slot i h.slots

def World.mark (h : World) (i : ObjectId) (r : Role) : World :=
  {h with slots := (i,r)::h.slots}

def World.fresh (h : World) (r : Role) (o : Object) : ObjectId × World :=
  let (i,t) := h.heap.allocate o
  (i,{h.mark i r with heap := t})

def resolve (x : String) : Env → Option V
  | [] => none
  | (y,v)::rest => if x = y then some v else resolve x rest

def World.read (h : World) (x : String) := resolve x h.vars

def World.bind (h : World) (x : String) (v : V) : Option World := do
  guard (h.read x).isNone
  return {h with vars := (x,v)::h.vars}

def World.assign (h : World) (x : String) (v : V) : Option World := do
  guard (h.read x).isSome
  return {h with vars := h.vars.map fun p => if p.1 = x then (x,v) else p}

def World.data (h : World) (i : ObjectId) (k : Key) : Option V := do
  let some ⟨_,.data v _ _ _⟩ ← search h.heap i k 12 | none
  return v

def World.has (h : World) (i : ObjectId) (k : Key) : Option Bool := do
  let o ← h.heap.node i
  match h.role i with
  | .partialObject | .names | .restricted => none
  | .builtIn | .ctor | .ordinary | .generatorCtor | .request _ =>
    guard (k == key "name" || k == key "length" || k == key "prototype")
    return (o.own k).isSome
  | _ => return (o.own k).isSome

def World.parent (h : World) (i : ObjectId) : Option V := do
  if let .names := h.role i then none
  let o ← h.heap.node i
  return (o.prototype.map Objects.Value.object).getD (.primitive .null)

def ancestor (h : Store) (target i : ObjectId) : Nat → Option Bool
  | 0 => none
  | n+1 => do
    let o ← h.node i
    match o.prototype with
    | none => return false
    | some j =>
      if target = j then return true
      ancestor h target j n

def World.instanceTest (h : World) (v : V) (i : ObjectId) : Option Bool := do
  guard (h.role i).callable
  let .object obj := v | return false
  if let .names := h.role obj then none
  let .object target ← h.data i (key "prototype") | none
  ancestor h.heap target obj 12

def World.typeof (h : World) : V → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.number _) => "number"
  | .primitive (.big _) => "bigint"
  | .primitive (.text _) => "string"
  | .symbol _ => "symbol"
  | .object i => if (h.role i).callable then "function" else "object"

def World.validator (h : World) : V → Option Status
  | .object i => (h.role i).status
  | _ => none
end JsProof.Test262.GeneratorMeta
