import Test262AggregateTargetProxy

/-!
The same ordinary constructor survives all loop iterations. Each iteration allocates a distinct forwarding closure, handler, proxy and nested argument lists. The live proxy link is stored in the internal-method hooks. The function's own prototype is writable, with the fresh object representation retained separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateTarget
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text noGetters)
open ErrorCause (hidden causeKey errorsKey Extension)
open ErrorIdentity (Target prototypeKey place seed Ready)
open AggregateFields (Store V p ctor empty)

def number (n : Nat) : V := .primitive (.number (.ofNat n))
def custom := seed.nodes.length
def payload (n : Nat) := ErrorCause.plain.put (varKey "x") (.fresh (number n))
def push (h : Store) (o : Object) := (place h false o).2

theorem size (h : Store) (o : Object) : (push h o).nodes.length = h.nodes.length + 1 := by
  change (h.nodes ++ [o]).length = _
  rw [List.length_append];rfl

def parent : Option Nat → Store
  | none => seed
  | some n => push seed (payload n)

def target (x : Option Nat) := (parent x).nodes.length
def functionPrototype (x : Option Nat) :=
  ErrorCause.plain.put ErrorIdentity.constructorKey (hidden (.object (target x)))
def start (x : Option Nat) :=
  push (push (parent x) (targetObject (target x + 1))) (functionPrototype x)

structure World (h : Store) (x : Option Nat) : Prop where
  valid : Ready h
  callable : h.node (target x) = some (targetObject (target x + 1))
  proto : h.node (target x + 1) = some (functionPrototype x)
  property : ∀ n, x = some n → h.node custom = some (payload n)

theorem first (x : Option Nat) : World (start x) x := by
  have ok : Ready (parent x) := by
    cases x with
    | none => exact ErrorIdentity.ready
    | some n => exact ErrorIdentity.ready.placed _ _
  have proto := ErrorIdentity.place_node (push (parent x) (targetObject (target x + 1))) false
    (functionPrototype x)
  rw [size] at proto
  refine ⟨(ok.placed _ _).placed _ _,
    ErrorIdentity.place_preserves _ _ (ErrorIdentity.place_node _ _ _),proto,?_⟩
  intro n eq
  cases eq
  exact ErrorIdentity.place_preserves _ _ (ErrorIdentity.place_preserves _ _
    (ErrorIdentity.place_node seed false (payload n)))

theorem World.keep {h t : Store} (w : World h x) (ext : Extension h t) (ready : Ready t) :
    World t x :=
  ⟨ready,ext.keeps _ _ w.callable,ext.keeps _ _ w.proto,fun _ eq => ext.keeps _ _ (w.property _ eq)⟩

def oneArg (base : ObjectId) : Object :=
  { prototype := some (ErrorIdentity.arrayProto .here)
    properties := [(varKey "0",.fresh (.object base)),
      (varKey "length",.data (number 1) true false false)] }

def getter : Object := { prototype := some Target.here.functionRoot }
def added (h : Store) := push h getter
def owned (h : Store) := push (added h) (handlerObject h.nodes.length)
def wrapper (h : Store) := push (owned h) {}
def inside (h : Store) := push (wrapper h) empty
def input (h : Store) := push (inside h) (oneArg (wrapper h).nodes.length)
def sites (h : Store) (x : Option Nat) : Sites :=
  ⟨target x,(added h).nodes.length,h.nodes.length,(owned h).nodes.length⟩

structure Supplied (h : Store) (x : Option Nat) : Prop where
  extension : Extension h (input h)
  world : World (input h) x
  method : (input h).node (sites h x).method = some getter
  link : Installed (input h) (sites h x) (target x + 1)
  fresh : h.nodes.length ≤ (sites h x).proxy
  array : (input h).node (wrapper h).nodes.length = some empty
  outer : (input h).node (inside h).nodes.length = some (oneArg (wrapper h).nodes.length)

theorem supplied {h : Store} (w : World h x) : Supplied h x := by
  have ga := Extension.add h false getter
  have ho := Extension.add (added h) false (handlerObject h.nodes.length)
  have ow := Extension.add (owned h) false {}
  have wi := Extension.add (wrapper h) false empty
  have io := Extension.add (inside h) false (oneArg (wrapper h).nodes.length)
  have prefix₁ := ga.trans ho
  have suffix₁ := (ow.trans wi).trans io
  have ext := prefix₁.trans suffix₁
  have ready : Ready (input h) := ((((w.valid.placed _ _).placed _ _).placed _ _).placed _ _).placed _ _
  have later := w.keep ext ready
  exact ⟨ext,later,(ho.trans suffix₁).keeps _ _ (ErrorIdentity.place_node _ _ _),
    ⟨later.callable,suffix₁.keeps _ _ (ErrorIdentity.place_node _ _ _),
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (Heap.node_lt w.callable) prefix₁.size)⟩,
    prefix₁.size,io.keeps _ _ (ErrorIdentity.place_node _ _ _),ErrorIdentity.place_node _ _ _⟩

end JsProof.Test262.AggregateTarget
