import FlowCoercion
/-!
Strict ordinary property references, ECMA-262 §§6.2.5 and 13.3.3.
Keep computed keys as values until GetValue or PutValue. In particular a
simple assignment evaluates the right side before converting the key.
The object search, data writes and prototype updates reuse the Test262
object model. Accessors run through the same request mechanism as calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Descriptor Found Object)
open Objects.Prototypes (walk encode decode legacyKey)

/-- A super reference retains a distinct receiver even for a null base. -/
inductive Reference where
  | localVar (name : String)
  | fixed (p : Fixed)
  | member (base raw : Val)
  | inherited (base raw receiver : Val)
  | hidden (base : Val) (owner : Nat) (name : String)
  deriving Repr, DecidableEq

def Reference.receiver : Reference → Val
  | .localVar _ | .fixed _ => .undef
  | .member base _ => base
  | .inherited _ _ self => self
  | .hidden base .. => base

namespace Act

def member (m : Module) (base raw : Val) (next : Nat → Key → Action Val) : Action Val :=
  match base with
  | .primitive .null | .primitive .undef => stop .typeError
  | .object id =>
    match propertyKey raw with
    | none => bind (toKey m raw) (next id)
    | some k => next id k
  | _ => .blocked "primitive wrapper"

/-- The represented String wrapper exposes its fixed length and indexed
code units. A missing property on the wrapper needs a prototype lookup.
The String prototype is opaque, so a miss is outside this rule. -/
def stringOwn (s : Values.Text) (k : Key) : Option Val :=
  if k = Objects.Assign.lengthKey then
    if s.length ≤ 9007199254740991 then some (num s.length) else none
  else
    match Objects.StringIndex.property s k with
    | some (.data v ..) => some v
    | _ => none

def stringMember (m : Module) (s : Values.Text) (raw : Val) (next : Val → Action Val) : Action Val :=
  bind (toKey m raw) fun k =>
    match stringOwn s k with
    | some v => next v
    | none => .blocked "string wrapper lookup"

/-- The ordinary chain starts at the captured base, even for an
extracted method. Accessors receive the actual this binding. -/
def superReadAt (m : Module) (receiver : Val) (id : Nat) (k : Key) : Action Val :=
  .read fun s =>
    if let some p := Proxy.barrier s.heap id k then .send (.intercept p (.read k receiver))
    else
      if (Module.callableIn m s.heap id).isSome && hiddenFunctionKey s.heap id k then
        match Module.callableAt m id with
        | some _ =>
          match special m s.heap k s.heap.nodes.length (some id) with
          | some (some d) => readDescriptor receiver d
          | _ => .blocked "function property"
        | none => readExtra m s.heap id k receiver
      else match Objects.search s.heap id k s.heap.nodes.length with
      | none => .blocked "invalid prototype path"
      | some (some hit) => readDescriptor receiver hit.descriptor
      | some none =>
        match fromRoot m s.heap id k with
        | none => .blocked "invalid prototype path"
        | some false => pure .undef
        | some true =>
          if k ≠ legacyKey then rootMethod m s.heap id k
          else match receiver with
          | .primitive .undef | .primitive .null => stop .typeError
          | .object i =>
            if Proxy.exotic s.heap i then .send (.intercept i .prototype)
            else if (Module.callableIn m s.heap i).isSome then .blocked "function prototype"
            else match s.heap.node i with
            | none => .blocked "missing receiver"
            | some o => pure (encode o.prototype)
          | _ => .blocked "primitive wrapper"

/-- OrdinarySetWithOwnDescriptor checks the receiver's own descriptor
without following the receiver's prototype. A receiver accessor cannot
replace a writable data descriptor on the base. Array length is checked
for writability before performing either value conversion. -/
def writeReceiver (m : Module) (s : World) (k : Key) (v : Val) : Val → Action Val
  | .object i =>
    if Proxy.exotic s.heap i then .send (.intercept i (.receiver k v true))
    else if (Module.callableIn m s.heap i).isSome && Module.opaqueFunction m s.heap i then
      .blocked "opaque super receiver"
    else match s.heap.node i with
    | none => .blocked "missing receiver"
    | some o =>
      match o.own k with
      | some (.data _ false ..) | some (.accessor ..) => stop .typeError
      | own =>
        if own.isNone && ((i = 0 && hiddenRootKey k) ||
            (i = Module.arrayProto m && arrayIntrinsic k)) then .blocked "intrinsic property"
        else if isArray s.heap i then ArrayStore.write s i k v
        else writeResult s v (Objects.writeData s.heap k v (.object i))
  | _ => stop .typeError

def superWriteAt (m : Module) (receiver : Val) (v : Val) (id : Nat) (k : Key) : Action Val :=
  .read fun s =>
    if let some p := Proxy.barrier s.heap id k then .send (.intercept p (.write k v receiver true))
    else
      if (Module.callableIn m s.heap id).isSome && hiddenFunctionKey s.heap id k then
        writeExtra m s id k v receiver (writeReceiver m s k v receiver)
      else match Objects.search s.heap id k s.heap.nodes.length with
      | none => .blocked "invalid prototype path"
      | some (some ⟨_,.data _ false ..⟩)
      | some (some ⟨_,.accessor _ none ..⟩) => stop .typeError
      | some (some ⟨_,.accessor _ (some setter) ..⟩) =>
        bind (.send (.invoke setter receiver [v])) fun _ => pure v
      | some (some ⟨_,.data _ true ..⟩) => writeReceiver m s k v receiver
      | some none =>
        if k ≠ legacyKey then writeReceiver m s k v receiver
        else match fromRoot m s.heap id k with
        | none => .blocked "invalid prototype path"
        | some false => writeReceiver m s k v receiver
        | some true =>
          match receiver with
          | .primitive .undef | .primitive .null => stop .typeError
          | .object i =>
            if Proxy.compactFunction m s.heap i then .blocked "function prototype"
            else changeProto m s i v
          | _ => pure v

def read (m : Module) : Reference → Action Val
  | .localVar x => localValue m x
  | .fixed w => pure (Module.fixedValue m w)
  | .hidden base owner name => Brand.read base owner name
  | .inherited base raw recv => member m base raw (superReadAt m recv)
  | .member (.primitive (.text s)) raw => stringMember m s raw pure
  | .member base raw => member m base raw (readAt m)

def write (m : Module) (ref : Reference) (v : Val) : Action Val :=
  match ref with
  | .localVar x => assignLocal x v
  | .fixed _ => stop .typeError
  | .hidden base owner name => Brand.write base owner name v
  | .inherited base raw recv => member m base raw (superWriteAt m recv v)
  | .member (.primitive (.text s)) raw => stringMember m s raw (fun _ => stop .typeError)
  | .member base raw => member m base raw (fun i k => writeAt m i k v)

/-- Object literals allocate before their fields, then create own data
properties in source order. A duplicate name retains its creation order. -/
def allocate : Action Nat :=
  .read fun s =>
    let (id,h) := s.heap.allocate {prototype := some 0}
    .write {s with heap := h} (pure id)

def defineField (id : Nat) (k : Key) (v : Val) : Action Unit :=
  .read fun s =>
    match s.heap.node id with
    | none => .blocked "missing literal"
    | some o =>
      let heap := s.heap.setNode id (o.put k (.fresh v))
      .write {s with heap} (pure ())

def installProto (m : Module) (id : Nat) (v : Val) : Action Unit :=
  .read fun s => bind (changeProto m s id v) fun _ => pure ()

end Act
end JsProof.Flow
