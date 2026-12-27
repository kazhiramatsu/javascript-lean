import Test262ProxyPrototypeStore
import Test262CallbackValue

/-!
An explicit completion carries all effects preceding an exception.
Only the ordinary part of the model can be used by callback-side
Object.setPrototypeOf and Object.preventExtensions statements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyPrototype
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Query where
  | get | set (proto : Option ObjectId) | extensible | prevent
  deriving Repr

def Query.method : Query → Method
  | .get => .get
  | .set _ => .set
  | .extensible => .extensible
  | .prevent => .prevent

def Query.extra : Query → List V
  | .set p => [fromProto p]
  | _ => []

inductive Error where
  | getter (m : Method)
  | callback (m : Method)
  | invalidPrototype
  | inconsistent (m : Method)
  | returnedFalse (m : Method)
  deriving Repr

def Error.kind : Error → Kind
  | .getter _ | .callback _ => .testError
  | _ => .typeError

inductive Event where
  | trap (proxy handler : ObjectId) (m : Method) (args : List V)
  | getter (proxy handler : ObjectId) (m : Method)
  | same (v : V)
  | truth (negated : Bool)
  | caught (cause : Error)
  deriving Repr

def Event.assertion : Event → Bool
  | .trap .. | .getter .. => false
  | _ => true

inductive Response where
  | normal (v : V)
  | abrupt (e : Error)
  deriving Repr

abbrev Action := Response × List Event × World

def ok (s : World) (v : V) : Action := (.normal v,[],s)
def bad (s : World) (err : Error) : Action := (.abrupt err,[],s)

def prepend (es : List Event) (out : Action) : Action := (out.1,es ++ out.2.1,out.2.2)

def proceed (out : Action) (next : V → World → Option Action) : Option Action :=
  match out with
  | (.abrupt ..,_,_) => some out
  | (.normal v,es,t) => do return prepend es (← next v t)

abbrev Machine := World → ObjectId → Query → Option Action

def setParent (s : World) (i : ObjectId) (proto : Option ObjectId) : Option (Bool × World) := do
  guard (i > regexProto && s.permitted proto)
  let _ ← s.ordinary i
  let (.normal b,h) ← Prototypes.set s.heap i proto | none
  return (b,{s with heap := h})

def close (s : World) (i : ObjectId) : Option World := do
  guard (i > regexProto)
  let o ← s.ordinary i
  return {s with heap := s.heap.setNode i {o with extensible := false}}

def direct (s : World) (i : ObjectId) : Query → Option Action
  | .get => do
    let o ← s.ordinary i
    return ok s (fromProto o.prototype)
  | .set p => do
    let (b,t) ← setParent s i p
    return ok t (flag b)
  | .extensible => do
    let o ← s.ordinary i
    return ok s (flag o.extensible)
  | .prevent => do return ok (← close s i) (flag true)

def bindArgs : List String → List V → ProxyCall.Env
  | [],_ => []
  | x::xs,v::vs => (x,v)::bindArgs xs vs
  | x::xs,[] => (x,.undef)::bindArgs xs []

def effect (s : World) (env : ProxyCall.Env) : Inner → Option World
  | .save x val => do
    guard (ProxyCall.lookup env x).isNone
    let (v,t) ← s.term env val
    t.assign x v
  | .add x => do
    guard (ProxyCall.lookup env x).isNone
    let .primitive (.number n) ← ProxyCall.lookup s.vars x | none
    let v ← CallbackScripts.exactAdd n (.ofNat 1)
    s.assign x (.primitive (.number v))
  | .push x units => do s.push (← s.idOf env x) units
  | .set x proto => do
    let i ← s.idOf env x
    let (v,t) ← s.term env proto
    let (true,t) ← setParent t i (← asProto v) | none
    return t
  | .prevent x => do close s (← s.idOf env x)

def effects (env : ProxyCall.Env) : World → List Inner → Option World
  | s,[] => some s
  | s,c::cs => do effects env (← effect s env c) cs

def called (i : ObjectId) (link : Link) (q : Query) : Event :=
  .trap i link.handler q.method (.object link.target :: q.extra)

def call (s : World) (i : ObjectId) (link : Link) (q : Query) (cb : Callback) :
    Option Action := do
  let env := bindArgs cb.params (.object link.target :: q.extra)
  let t ← effects env s cb.effects
  let event := called i link q
  match cb.exit with
  | .normal expr =>
    let (v,r) ← t.term env expr
    return (.normal v,[event],r)
  | .raises => return (.abrupt (.callback q.method),[event],t)
end JsProof.Test262.ProxyPrototype
