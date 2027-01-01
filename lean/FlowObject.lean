import FlowProperty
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

def inspect (m : Module) (i : Nat) {A : Type} (f : Object → A) : Action A :=
  .read fun s =>
    if (Module.functionAt m i).isSome then .blocked "function descriptors"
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

def perform (m : Module) {A : Type} : Objects.Assign.Request A → Action A
  | .box v => sourceBox v
  | .keys i => inspect m i Object.ownKeys
  | .own i k => inspect m i (·.own k)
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
  | some p =>
    if p.any (fun i => (Module.functionAt m i).isSome) then .blocked "function prototype"
    else if desc ≠ .undef then .blocked "Object.create property descriptors"
    else .read fun s =>
      let (id,h) := s.heap.allocate {prototype := p}
      .write {s with heap := h} (pure (.object id))

def objectProto (m : Module) : Val → Action Val
  | .primitive .null | .primitive .undef => stop .typeError
  | .object i => Transfer.inspect m i (fun o => encode o.prototype)
  | _ => .blocked "primitive prototype"

def objectSetProto (m : Module) (target proto : Val) : Action Val :=
  match target, decode proto with
  | .primitive .null, _ | .primitive .undef, _ | _, none => stop .typeError
  | .object i, some _ =>
    if (Module.functionAt m i).isSome then .blocked "function prototype"
    else .read fun s => bind (changeProto m s i proto) fun _ => pure target
  | _, some _ => pure target

def objectHas (m : Module) (base raw : Val) : Action Val :=
  match base with
  | .primitive .null | .primitive .undef => stop .typeError
  | _ => bind (toKey raw) fun k =>
    match base with
    | .object i =>
      if (Module.functionAt m i).isSome then .blocked "function descriptors"
      else if i = 0 && intrinsic k then pure (flag true)
      else Transfer.inspect m i fun o => flag (o.own k).isSome
    | .primitive (.text s) =>
      pure (flag (decide (k = Objects.Assign.lengthKey) || (Objects.StringIndex.property s k).isSome))
    | _ => pure (flag false)

def extensible (m : Module) : Val → Action Val
  | .object i => Transfer.inspect m i fun o => flag o.extensible
  | _ => pure (flag false)

def closeObject (m : Module) (v : Val) : Action Val :=
  match v with
  | .object i =>
    if (Module.functionAt m i).isSome then .blocked "function extensibility"
    else .read fun s =>
      match s.heap.node i with
      | none => .blocked "missing object"
      | some o =>
        .write {s with heap := s.heap.setNode i {o with extensible := false}} (pure v)
  | _ => pure v

def intrinsicCall (m : Module) (method : ObjectMethod) (args : List Val) : Action Val :=
  let x := args.headD .undef
  let y := args.tail.headD .undef
  match method with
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
