import FlowDescriptor
import ObjectAssign
import ObjectKeys

/-!
The Object methods below use the same ordinary heap as property
references. Object.assign interprets the profile's request tree so that
accessors can make guarded calls, mutate the heap or terminate abruptly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Object Descriptor)
open Objects.Prototypes (encode decode)

namespace Transfer

def perform (m : Module) {A : Type} : Objects.Assign.Request A → Action A
  | .box v => sourceBox v
  | .keys i => .read fun s =>
    if Proxy.exotic s.heap i then Proxy.keys m i else inspect m i Object.ownKeys
  | .own i k => .read fun s =>
    if Proxy.exotic s.heap i then Proxy.own m i k else inspect m i (·.own k)
  | .read i k => Act.readAt m i k
  | .write i k v => Act.bind (Act.writeAt m i k v) fun _ => Act.pure true

def execute (m : Module) {A : Type} : Objects.Assign.Plan A → Action A
  | .done a => Act.pure a
  | .typeError => Act.stop .typeError
  | .step r k => Act.bind (perform m r) fun v => execute m (k v)

def acceptsTarget : Val → Bool
  | .object _ | .primitive .null | .primitive .undef => true
  | _ => false

def assign (m : Module) (target : Val) (sources : List Val) : Action Val :=
  if acceptsTarget target then execute m (Objects.Assign.program target sources)
  else .blocked "assignment wrapper"

end Transfer

namespace Act

def objectCreate (m : Module) (proto desc : Val) : Action Val :=
  match decode proto with
  | none => stop .typeError
  | some p => .read fun s =>
    if p.any (Proxy.exotic s.heap) then .blocked "proxy as prototype"
    else if p.any (fun i => (Module.callableIn m s.heap i).isSome) then .blocked "function prototype"
    else
      let (id,h) := s.heap.allocate {prototype := p}
      .write {s with heap := h}
        (if desc = .undef then pure (.object id) else Defs.many m (.object id) desc)

def isClass (h : Heap) (i : Nat) : Bool :=
  ((closureAt h i).bind Closure.classData).isSome

def objectProto (m : Module) : Val → Action Val
  | .primitive .null | .primitive .undef => stop .typeError
  | .object i => .read fun s =>
    if Proxy.exotic s.heap i then Proxy.prototype m i
    else if i = Module.functionProto m then pure (.object 0)
    else if (Module.callableIn m s.heap i).isSome && !isClass s.heap i then
      .blocked "function prototype"
    else Transfer.inspect m i (fun o => encode o.prototype)
  | _ => .blocked "primitive prototype"

def objectSetProto (m : Module) (target proto : Val) : Action Val :=
  match target, decode proto with
  | .primitive .null, _ | .primitive .undef, _ | _, none => stop .typeError
  | .object i, some proposed => .read fun s =>
    if Proxy.exotic s.heap i then Proxy.setPrototype m i proposed true
    else if proposed.any (Proxy.exotic s.heap) then .blocked "proxy as prototype"
    else if isClass s.heap i then
      if proposed = some 0 then .blocked "class inheriting directly from Object.prototype"
      else writeResult s target (Objects.Prototypes.Change.update 0 s.heap i proposed)
    else if (Module.callableIn m s.heap i).isSome then .blocked "function prototype"
    else bind (changeProto m s i proto) fun _ => pure target
  | _, some _ => pure target

def objectHas (m : Module) (base raw : Val) : Action Val :=
  match base with
  | .primitive .null | .primitive .undef => stop .typeError
  | _ => bind (toKey raw) fun k =>
    match base with
    | .object i => .read fun s =>
      if Proxy.exotic s.heap i then bind (Proxy.own m i k) fun d => pure (flag d.isSome)
      else if Module.opaqueFunction m s.heap i then .blocked "function descriptors"
      else if (i = 0 && intrinsic k) || (i = Module.arrayProto m && arrayIntrinsic k) then
        pure (flag true)
      else Transfer.inspect m i fun o => flag (o.own k).isSome
    | .primitive (.text s) =>
      pure (flag (decide (k = Objects.Assign.lengthKey) || (Objects.StringIndex.property s k).isSome))
    | _ => pure (flag false)

def extensible (m : Module) : Val → Action Val
  | .object i => Proxy.extensible m i
  | _ => pure (flag false)

def closeObject (m : Module) (v : Val) : Action Val :=
  match v with
  | .object i => .read fun s =>
    if Proxy.exotic s.heap i then Proxy.prevent m i true
    else if Module.opaqueFunction m s.heap i then .blocked "function extensibility"
    else
      match s.heap.node i with
      | none => .blocked "missing object"
      | some o =>
        .write {s with heap := s.heap.setNode i {o with extensible := false}} (pure v)
  | _ => pure v

def intrinsicCall (m : Module) (method : ObjectMethod) (args : List Val) : Action Val :=
  let x := args.headD .undef
  let y := args.tail.headD .undef
  match method with
  | .define => Defs.one m x y (args.tail.tail.headD .undef)
  | .defineMany => Defs.many m x y
  | .ownDescriptor => Defs.descriptor m x y
  | .ownDescriptors => Defs.descriptors m x
  | .assign => Transfer.assign m x args.tail
  | .create => objectCreate m x y
  | .isValue => pure (flag (decide (x = y)))
  | .hasOwn => objectHas m x y
  | .getProto => objectProto m x
  | .setProto => objectSetProto m x y
  | .extensible => extensible m x
  | .preventExtensions => closeObject m x

end Act
end JsProof.Flow
