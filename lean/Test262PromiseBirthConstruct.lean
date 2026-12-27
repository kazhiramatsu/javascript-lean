import Test262PromiseBirthRealm

/-!
A missing newTarget is distinct from the absence of a usable binding. TypeError before prototype access preserves the projected state. For a valid call, Get on the supplied newTarget precedes creation of the promise and its resolving pair.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBirth
open Objects (ObjectId)
open GeneratorMeta (Store)
open PromiseSurface (Pending proto allocate)

structure Frame where
  receiver : V
  arguments : List V
  deriving Repr

def frame (strict : Bool) (p : Pending) : Frame :=
  ⟨thisBinding strict,[.object p.functions.first,.object p.functions.second]⟩

def Frame.argument (f : Frame) (second : Bool) : V :=
  let tail := if second then f.arguments.tail else f.arguments
  tail.headD .undef

inductive Capture where
  | empty
  | receiver (v : V)
  | callbacks (resolve reject : V) (arity : Nat)
  deriving Repr

def Frame.execute (f : Frame) : Executor → Capture
  | .receiver => .receiver f.receiver
  | .save a b => .callbacks (f.argument a) (f.argument b) f.arguments.length
  | _ => .empty

inductive Event where
  | missing
  | bad (target : ObjectId)
  | abrupt (target exception : ObjectId)
  | executed (target : ObjectId) (p : Pending) (f : Frame)
  deriving Repr

def Event.failure : Event → Option Error
  | .missing | .bad _ => some .typeError
  | .abrupt .. => some .testError
  | .executed .. => none

def Event.accessed : Event → Option ObjectId
  | .abrupt target _ | .executed target _ _ => some target
  | _ => none

structure Receipt where
  after : State
  event : Event
  capture : Capture := .empty
  deriving Repr

def State.heapAfter (s : State) (h : Store) : World :=
  {s.world with heap := h}

def failAccess (s : State) (id error : ObjectId) (h : Store) : Receipt :=
  {after := {s with world := s.heapAfter h},event := .abrupt id error}

def enter (strict : Bool) (s : State) (exec : Executor) (id : ObjectId) (h : Store) : Receipt :=
  let p := allocate (s.heapAfter h) s.memory
  let f := frame strict p
  let t := {s with memory := p.tasks,world := p.functions.world,live := some p.promise}
  ⟨t,.executed id p f,f.execute exec⟩

def resume (strict : Bool) (s : State) (e : Executor) (id : ObjectId) :
    Objects.Outcome Unit V → Option Receipt
  | (.throwValue (.object error),h) => some (failAccess s id error h)
  | (.normal (.object parent),h) =>
    if parent = proto then some (enter strict s e id h) else none
  | _ => none

def launch (strict : Bool) (s : State) (e : Executor) (id : ObjectId) : Option Receipt :=
  if (s.world.role id).constructible then
    if e.callable then (s.read id).bind (resume strict s e id)
    else some {after := s,event := .bad id}
  else none

def construct (strict : Bool) (s : State) (q : Request) : Option Receipt :=
  match s.resolve q.site with
  | none => none
  | some none => some {after := s,event := .missing}
  | some (some id) => launch strict s q.executor id

end JsProof.Test262.PromiseBirth
