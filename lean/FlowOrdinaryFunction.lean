import FlowCapture
import FlowProperty

/-!
A named function expression adds a private, immutable name between its
parameters and the captured environment. This name can be used for
recursion and never leaks into the creator. A concise method has a home
object and no own prototype property. Both receive a strict call's this.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)

namespace Closure

def inner (name : Option String) (id : Nat) (frames : List Frame) : List Frame :=
  match name with
  | none => frames
  | some x => [⟨x,.direct (.object id),false⟩] :: frames

def bind (s : World) (binding : Option String) (ps : List String) (body : List Stmt)
    (name : Option Values.Text) (mode : ClosureMode) : Closure :=
  let frame := match mode with
    | .method home => Env.methodFrame home
    | _ => Env.targetFrame .undef
  ⟨ps,body,name,.undef,inner binding s.heap.nodes.length
    (frame :: (Env.share s.frames s.heap.extra.cells).1),mode⟩

def register (s : World) (fn : Closure) (objects : Heap) : World :=
  let shared := Env.share s.frames s.heap.extra.cells
  let slots := {s.heap.extra with
    closures := (s.heap.nodes.length,fn) :: s.heap.extra.closures
    cells := shared.2}
  {s with heap := {objects with extra := slots},frames := shared.1}

def constructor (ps : List String) (name : Option Values.Text) (proto : Nat) : Object :=
  (surface ps name).put (key "prototype") (.data (.object proto) true false false)

def ordinary (s : World) (binding : Option String) (ps : List String) (body : List Stmt)
    (name : Option Values.Text) : World :=
  let id := s.heap.nodes.length
  let h := (s.heap.allocate (constructor ps name (id + 1))).2
  register s (bind s binding ps body name .ordinary) (h.allocate (prototype id)).2

def function (binding : Option String) (ps : List String) (body : List Stmt)
    (name : Option Values.Text) : Action Val :=
  .read fun s => .write (ordinary s binding ps body name) (Act.pure (.object s.heap.nodes.length))

def propertyName : Key → Option Values.Text
  | .symbol i =>
    (WellKnown.decode i).map fun w => ascii ("[Symbol." ++ w.name ++ "]")
  | .string units => some units

def displayName (kind : MethodKind) (k : Key) : Option Values.Text :=
  (propertyName k).map fun units =>
    match kind with
    | .plain => units
    | .getter => [103,101,116,32] ++ units
    | .setter => [115,101,116,32] ++ units

def method (s : World) (home : Nat) (k : Key) (kind : MethodKind) (ps : List String)
    (body : List Stmt) : World :=
  let name := displayName kind k
  register s (bind s none ps body name (.method home)) (s.heap.allocate (surface ps name)).2

def createMethod (home : Nat) (k : Key) (kind : MethodKind) (ps : List String)
    (body : List Stmt) : Action Val :=
  .read fun s => .write (method s home k kind ps body) (Act.pure (.object s.heap.nodes.length))

end Closure

namespace Act

/-- A literal's later accessor retains the other half of an existing
accessor pair. An intervening data property clears both halves. -/
def methodField (kind : MethodKind) (fn : Nat) (old : Option Descriptor) : Descriptor :=
  match kind with
  | .plain => .fresh (.object fn)
  | .getter =>
    let set := match old with
      | some (.accessor _ setter ..) => setter
      | _ => none
    .accessor (some fn) set true true
  | .setter =>
    let get := match old with
      | some (.accessor getter _ ..) => getter
      | _ => none
    .accessor get (some fn) true true

def defineMethod (home : Nat) (k : Key) (kind : MethodKind) (v : Val) : Action Unit :=
  .read fun s =>
    match s.heap.node home, v with
    | some o, .object fn =>
      let heap := s.heap.setNode home (o.put k (methodField kind fn (o.own k)))
      .write {s with heap} (pure ())
    | _, _ => .blocked "invalid method definition"

end Act
end JsProof.Flow
