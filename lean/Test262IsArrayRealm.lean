import ObjectIsArrayPath
import Test262IsArrayRead
import Test262ArrayRealm
import Test262ConstructorCalls

/-! Script realm for the IsArray profile. Handler tables are materialized
but the operation can observe only the brand and revocable target slot.
The prototype of an ordinary instance is obtained from its constructor.
Array.isArray metadata comes from the existing intrinsic table. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.IsArrayScripts
open Objects Values

abbrev Realm := ArrayScripts.Realm
abbrev V := Objects.Value

def signature : Option Properties.Method :=
  Constructors.lookup (Properties.standard "Array") ["Array","isArray"]

structure State where
  realm : Realm
  links : List (ObjectId × Proxies.Link) := []
  handle : Option ObjectId := none
  math : ObjectId
  json : ObjectId
  global : ObjectId

def initial : State :=
  let (math,h₁) := ArrayScripts.initial.allocate {}
  let (json,h₂) := h₁.allocate {}
  let (global,h₃) := h₂.allocate {}
  {realm := h₃,math := math,json := json,global := global}

def link (s : State) (i : ObjectId) : Proxies.Link :=
  match s.links.find? (fun p => p.1 == i) with
  | some pair => pair.2
  | none => .ordinary

def brands (s : State) : Arrays.Brands ArrayScripts.State :=
  ⟨ArrayScripts.isArray,fun _ i => link s i⟩

def ordinary (ps : List (Key × ArrayScripts.Constant)) : Object :=
  {prototype := some ArrayScripts.objectProto,
   properties := ps.map (fun p => (p.1,.fresh (.primitive p.2.value)))}

def asObject (s : State) (o : Object) : V × State :=
  let (i,h) := s.realm.allocate o
  (.object i,{s with realm := h})

private def protoKey : Key := .string (Assignments.ascii "prototype")

def closure (s : State) : V × State :=
  let (proto,h) := s.realm.allocate (ordinary [])
  let fn : Object :=
    {prototype := some ArrayScripts.functionProto,
     properties := [(protoKey,.data (.object proto) true false false)]}
  asObject {s with realm := h} fn

def childInstance (s : State) : Option (V × State) := do
  let .object fn ← ArrayScripts.lookup s.realm "Con" | none
  let o ← s.realm.node fn
  let .data (.object proto) .. ← o.own protoKey | none
  return asObject s {prototype := some proto}

def Input.eval (s : State) : Input → Option (V × State)
  | .base b => (b.eval s.realm).map (fun r => (r.1,{s with realm := r.2}))
  | .object fields => some (asObject s (ordinary fields))
  | .variableRef id => (ArrayScripts.lookup s.realm id).map (fun v => (v,s))
  | .handleProxy => s.handle.map (fun id => (.object id,s))
  | .child => childInstance s
  | .other .math => some (.object s.math,s)
  | .other .json => some (.object s.json,s)
  | .other .global => some (.object s.global,s)
  | .other .function => some (closure s)
  | .other .date | .other .regexp | .other .syntaxError => some (asObject s {})

def bind (s : State) (name : String) (v : V) : State :=
  {s with realm := ArrayScripts.declare s.realm name v}

def setPrototype (s : State) : Option State := do
  let .object fn ← ArrayScripts.lookup s.realm "Con" | none
  let .object proto ← ArrayScripts.lookup s.realm "proto" | none
  let o ← s.realm.node fn
  let d ← o.replacement protoKey (.object proto)
  return {s with realm := s.realm.setNode fn (o.put protoKey d)}

-- A captured arguments object has ordinary indexed own data and length.
-- Parameter aliasing is unobservable because the function has no formals.
def captured (args : List ArrayScripts.Constant) : Object :=
  let slots := args.map (fun p => some (Objects.Value.primitive p.value))
  {prototype := some ArrayScripts.objectProto, properties :=
    (Assign.lengthKey,.data (.primitive (.number (.ofNat args.length))) true false true) ::
      Arrays.cells 0 slots}

def handlerObject (h : Realm) : Handler → ObjectId × Realm
  | .empty => h.allocate (ordinary [])
  | .throwing name =>
    let (fn,next) := h.allocate {prototype := some ArrayScripts.functionProto}
    next.allocate
      {prototype := some ArrayScripts.objectProto,
       properties := [(.string (Assignments.ascii name),.fresh (.object fn))]}

def createProxy (s : State) (target : ObjectId) (handler : Handler) : ObjectId × State :=
  let (g,h₁) := handlerObject s.realm handler
  let (p,h₂) := h₁.allocate {}
  (p,{s with realm := h₂,links := (p,.live target g) :: s.links})

def revoke (s : State) (p : ObjectId) : State :=
  {s with links := (p,.revoked) :: s.links}

def install (s : State) (target : Input) (handler : Handler) : Option (ObjectId × State) := do
  let (.object t,ready) ← target.eval s | none
  return createProxy ready t handler

def test (s : State) (arg : Input) (expected : Objects.Completion Bool) : Option State := do
  let (input,ready) ← arg.eval s
  let (answer,h) ← Arrays.isArray (brands ready) ready.realm input
  if answer = expected then some {ready with realm := h} else none

def step (s : State) : Statement → Option State
  | .store id input => do
    guard (ArrayScripts.lookup s.realm id).isNone
    let (v,next) ← input.eval s
    return bind next id v
  | .capture args => do
    guard (ArrayScripts.lookup s.realm "arg").isNone
    let (v,next) := asObject s (captured args)
    return bind next "arg" v
  | .alias => do
    guard (ArrayScripts.lookup s.realm "f").isNone
    let method ← signature
    let d : Descriptor := .data (.primitive (.number (.ofNat method.length))) false false true
    let (v,next) := asObject s
      {prototype := some ArrayScripts.functionProto,
       properties := [(Assign.lengthKey,d)]}
    return bind next "f" v
  | .setPrototype => setPrototype s
  | .proxy id target handler => do
    guard (ArrayScripts.lookup s.realm id).isNone
    let (p,next) ← install s target handler
    return bind next id (.object p)
  | .revocable target handler => do
    guard s.handle.isNone
    let (p,next) ← install s target handler
    return {next with handle := some p}
  | .revoke => do
    let p ← s.handle
    return revoke s p
  | .same arg expected => test s arg (.normal expected)
  | .throws arg => test s arg .typeError
  | .arity n => do
    let method ← signature
    if n = method.length then some s else none
  | .kind text => do
    let .object _ ← ArrayScripts.lookup s.realm "f" | none
    if text = Assignments.ascii "function" then some s else none

def execute (s : State) : List Statement → Option State
  | [] => some s
  | x :: xs => (step s x).bind (fun next => execute next xs)

def observes : Statement → Bool
  | .same .. | .throws .. | .arity .. | .kind .. => true
  | _ => false

def check (xs : List Statement) : Bool :=
  signature.isSome && xs.any observes && (execute initial xs).isSome

end JsProof.Test262.IsArrayScripts
