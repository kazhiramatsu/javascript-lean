import FlowProperty
import ObjectDefineProperty
import ObjectDefineProperties
import ObjectOwnDescriptors

/-!
Property descriptors in a realm with ordinary objects. Each field is
looked up in the current state. Getters run as real calls and may change
later fields, the target, or the remaining descriptor objects. The second
pass of Object.defineProperties reuses the Test262 commit operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)
open Objects.Properties (Field Fields Entries)

namespace Transfer

def inspect (m : Module) (i : Nat) {A : Type} (f : Object → A) : Action A :=
  .read fun s =>
    if Module.opaqueFunction m s.heap i then .blocked "function descriptors"
    else match s.heap.node i with
      | some o => Act.pure (f o)
      | none => .blocked "missing object"

/-- A temporary source wrapper has only its own descriptors observed.
Its identity never escapes via the result. Target boxing would expose
the wrapper, so it needs a realm with the actual built-in prototypes. -/
def sourceBox (v : Val) : Action Nat :=
  match Objects.Assign.wrapper (fun _ => none) v with
  | none => .blocked "assignment source wrapper"
  | some o => .read fun s =>
    let (id,h) := s.heap.allocate o
    .write {s with heap := h} (Act.pure id)

end Transfer

namespace Defs
open Act (bind pure)

def callable (m : Module) (h : Heap) (i : Nat) := (Module.callableIn m h i).isSome

def fill (m : Module) (d : Fields) (f : Field) (v : Val) : Action Fields :=
  .read fun s =>
    match f.fill (callable m s.heap) d v with
    | none => Act.stop .typeError
    | some next => pure next

def fetch (m : Module) (src : Nat) (d : Fields) (f : Field) : Action Fields :=
  .read fun s =>
    match Objects.search s.heap src f.key s.heap.nodes.length with
    | none => .blocked "descriptor lookup"
    | some none => pure d
    | some (some hit) => bind (Act.readOwn src hit.descriptor) (fill m d f)

def convert (m : Module) (src : Nat) (d : Fields) : List Field → Action Fields
  | [] => if d.valid then pure d else Act.stop .typeError
  | f :: fs => bind (fetch m src d f) fun next => convert m src next fs

def toFields (m : Module) : Val → Action Fields
  | .object i => .read fun s =>
    if callable m s.heap i then .blocked "function descriptors"
    else convert m i {} Objects.Properties.order
  | _ => Act.stop .typeError

def source : Val → Action Nat
  | .object i => pure i
  | .primitive .null | .primitive .undef => Act.stop .typeError
  | v => Transfer.sourceBox v

def runHeap (op : Heap → Option (Objects.Outcome Slots Val)) : Action Val :=
  .read fun s =>
    match op s.heap with
    | none => .blocked "missing descriptor target"
    | some r => Act.complete s r

def commit (m : Module) (i : Nat) (ds : Entries) : Action Val :=
  .read fun s =>
    if i = 0 || Module.opaqueFunction m s.heap i then .blocked "intrinsic descriptor target"
    else if isArray s.heap i then
      if i = Module.arrayProto m && ds.any (fun p => Act.arrayIntrinsic p.1) then
        .blocked "intrinsic descriptor target"
      else ArrayStore.commit i ds
    else runHeap fun h => Objects.Properties.commit h i ds

def install (m : Module) (i : Nat) (k : Key) (d : Fields) : Action Val :=
  .read fun s =>
    if i = 0 && Act.hiddenRootKey k || Module.opaqueFunction m s.heap i then .blocked "intrinsic descriptor target"
    else if isArray s.heap i then
      if i = Module.arrayProto m && Act.arrayIntrinsic k then .blocked "intrinsic descriptor target"
      else ArrayStore.commit i [(k,d)]
    else runHeap fun h => Objects.Properties.applyOne .object h i k d

def one (m : Module) (target raw attrs : Val) : Action Val :=
  match target with
  | .object i => bind (Act.toKey raw) fun k => bind (toFields m attrs) (install m i k)
  | _ => Act.stop .typeError

def collect (m : Module) (src : Nat) : List Key → Action Entries
  | [] => pure []
  | k :: ks =>
    bind (Transfer.inspect m src (·.own k)) fun own =>
      if own.any Descriptor.enumerable then
        bind (Act.readAt m src k) fun v =>
          bind (toFields m v) fun d =>
            bind (collect m src ks) fun tail => pure ((k,d)::tail)
      else collect m src ks

def many (m : Module) (target props : Val) : Action Val :=
  match target with
  | .object i =>
    bind (source props) fun j =>
      bind (Transfer.inspect m j Object.ownKeys) fun keys =>
        bind (collect m j keys) (commit m i)
  | _ => Act.stop .typeError

def asValue : Option Nat → Val
  | some i => .object i
  | none => .undef

/-- FromPropertyDescriptor creates plain data properties including
`get` and `set`. Merely inspecting a descriptor calls neither method. -/
def bag (d : Descriptor) : Object :=
  let entries : List (Key × Descriptor) :=
    match d with
    | .data v w .. => [(Field.value.key,.fresh v),(Field.writable.key,.fresh (flag w))]
    | .accessor g s .. =>
      [(Field.getter.key,.fresh (asValue g)),(Field.setter.key,.fresh (asValue s))]
  { prototype := some 0
    properties := entries ++ [(Field.enumerable.key,.fresh (flag d.enumerable)),
      (Field.configurable.key,.fresh (flag d.configurable))] }

def reify : Option Descriptor → Action Val
  | none => pure .undef
  | some d => .read fun s =>
    let (i,h) := s.heap.allocate (bag d)
    .write {s with heap := h} (pure (.object i))

def descriptor (m : Module) (target raw : Val) : Action Val :=
  bind (source target) fun i => bind (Act.toKey raw) fun k =>
    if (i = 0 && Act.intrinsic k) || (i = Module.arrayProto m && Act.arrayIntrinsic k) then
      .blocked "intrinsic property"
    else bind (Transfer.inspect m i (·.own k)) reify

def descriptors (m : Module) (target : Val) : Action Val :=
  bind (source target) fun i =>
    if i = 0 || i = Module.arrayProto m then .blocked "intrinsic descriptors"
    else bind (Transfer.inspect m i id) fun src =>
      .read fun s =>
        let (id,h) := Objects.OwnDescriptors.run 0 bag s.heap src
        .write {s with heap := h} (pure (.object id))

end Defs
end JsProof.Flow
