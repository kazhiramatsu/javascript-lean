import Test262ClassError
import Test262ClassScale

/- Closures capture the constructor identity, not the receiver. Ordinary
   method lookup traverses the constructor or instance prototype chain.
   The final call can replace the receiver with Function.prototype.call.
   An exhausted budget never denotes a JavaScript exception. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values Objects

-- Only decoded IdentifierNames reach this operation from the parser.
-- They contain no quotes, escape markers or line terminators.
def nameKey (name : String) : Option Key := do
  let (units,[]) ← Text.quoted '"' (bytes name ++ ['"']) | none
  return .string units

def define (h : Store) (id : ObjectId) (name : String) (desc : Descriptor) :
    Option Store := do
  let obj ← h.node id
  let key ← nameKey name
  return h.setNode id (obj.put key desc)

def publicMethod (h : Store) (source : ObjectId) (name : String) : Option ObjectId := do
  let key ← nameKey name
  let some prop ← search h source key h.nodes.length | none
  let .data (.object id) .. := prop.descriptor | none
  return id

def bound (h : Store) (name : String) : Option ObjectId :=
  match lookup name h.extra.classes with
  | some cls => some cls.ctor
  | none => lookup name h.extra.locals

structure Frame where
  owner : ObjectId
  receiver : ObjectId
  arg : Datum
  deriving Repr

def Frame.address (k : Frame) (base : Base) (label : String) : Address :=
  ⟨match base with | .self => k.receiver | .owner => k.owner, k.owner, label⟩

def Frame.eval (k : Frame) : Atom → Datum
  | .parameter => k.arg
  | .literal v => v

def perform (f : Apply) (h : Store) (k : Frame) : Action → Option Computed
  | .value a => some (.normal (k.eval a),h)
  | .raiseHarness message => some (throwHarness h message)
  | .raiseType => some (.typeError,h)
  | .raisePrimitive a => some (.throwValue (.primitive (k.eval a)),h)
  | .capture a =>
    let v := k.eval a
    some (.normal v,{h with extra := {h.extra with cell := v}})
  | .scale divide a factor => do
    let v ← scaled divide (k.eval a) factor
    return (.normal v,h)
  | .read base label => privateRead f h (k.address base label)
  | .write base label rhs => privateWrite f h (k.address base label) (k.eval rhs)
  | .call base label arg => privateCall f h (k.address base label) (k.eval arg)
  | .publicCall name => do
    let id ← publicMethod h k.receiver name
    f id k.receiver .undef h

def bodyRun (f : Apply) (h : Store) (k : Frame) (b : Body) : Option Computed :=
  match b.effect with
  | none => perform f h k b.result
  | some act => do
    let out ← perform f h k act
    out.bind (fun _ next => perform f next k b.result)

def applyCode : Nat → Apply
  | 0 => fun _ _ _ _ => none
  | n+1 => fun id receiver arg h => do
    let code ← lookup id h.extra.functions
    bodyRun (applyCode n) h ⟨code.owner,receiver,arg⟩ code.body

def invoke (f : Apply) (h : Store) (i : Invocation) : Option Computed := do
  let source ← bound h i.source
  let id ← publicMethod h source i.method
  let receiver ← match i.receiver with
    | none => some source
    | some r => bound h r
  f id receiver i.arg h

theorem lexical_receiver (n : Nat) (h : Store) (id receiver : ObjectId) (arg : Datum)
    (code : Code) (closure : lookup id h.extra.functions = some code) :
    applyCode (n+1) id receiver arg h =
      bodyRun (applyCode n) h ⟨code.owner,receiver,arg⟩ code.body := by
  simp only [applyCode, closure]
  rfl

theorem private_receiver (f : Apply) (h : Store) (receiver owner : ObjectId) (arg : Datum)
    (label : String) (missing : findSlot h ⟨receiver,owner,label⟩ = none) :
    perform f h ⟨owner,receiver,arg⟩ (.call .self label .parameter) = some (.typeError,h) :=
  (wrong_brand f h _ arg missing).2.2

theorem static_owner (f : Apply) (h : Store) (receiver owner : ObjectId) (arg : Datum)
    (label : String) (v : Datum) (field : findSlot h ⟨owner,owner,label⟩ = some (.field v)) :
    perform f h ⟨owner,receiver,arg⟩ (.read .owner label) = some (.normal v,h) := by
  change privateRead f h ⟨owner,owner,label⟩ = _
  rw [privateRead,field]

theorem after_effect (f : Apply) (h h' : Store) (k : Frame) (a b : Action) (v : Datum)
    (done : perform f h k a = some (.normal v,h')) :
    bodyRun f h k ⟨some a,b⟩ = perform f h' k b := by
  simp only [bodyRun,done]
  rfl

theorem abrupt_effect (f : Apply) (h h' : Store) (k : Frame) (a b : Action)
    (failed : perform f h k a = some (.typeError,h')) :
    bodyRun f h k ⟨some a,b⟩ = some (.typeError,h') := by
  simp only [bodyRun,failed]
  rfl

end JsProof.Test262.Classes
