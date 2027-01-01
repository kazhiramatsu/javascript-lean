import FlowArrayStore
import FlowPrivate
import FlowProxyPath
import ObjectPrototypeChange
import ObjectStringExotic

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
  | hasInstanceSymbol
  | member (base raw : Val)
  | inherited (base raw receiver : Val)
  | hidden (base : Val) (owner : Nat) (name : String)
  deriving Repr, DecidableEq

def Reference.receiver : Reference → Val
  | .localVar _ | .hasInstanceSymbol => .undef
  | .member base _ => base
  | .inherited _ _ self => self
  | .hidden base .. => base

namespace Act

def complete (s : World) (r : Objects.Outcome Slots Val) : Action Val :=
  .write {s with heap := r.2} (match r.1 with
    | .normal v => pure v
    | .typeError => stop .typeError
    | .throwValue e => stop (.throwValue e))

def writeResult (s : World) (value : Val) : Option (Objects.Outcome Slots Bool) → Action Val
  | none => .blocked "invalid object graph"
  | some r => complete s (Objects.strictResult value r)

/-- Properties supplied by a fresh realm's Object.prototype. On an
ordinary miss their omission cannot justify an undefined answer. -/
def intrinsic (k : Key) : Bool :=
  [ "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
    "toString", "toLocaleString", "valueOf", "__proto__", "__defineGetter__",
    "__defineSetter__", "__lookupGetter__", "__lookupSetter__" ].any
    (fun name => decide (key name = k))

/-- The represented realm has no host additions. Stop on omitted
standard properties before treating a prototype hit as an absence. -/
def arrayIntrinsic (k : Key) : Bool :=
  ["at", "concat", "constructor", "copyWithin", "entries", "fill", "flat", "flatMap",
   "includes", "indexOf", "join", "keys", "lastIndexOf", "pop", "push", "reverse",
   "shift", "slice", "sort", "splice", "toLocaleString", "toReversed", "toSorted",
   "toSpliced", "toString", "unshift", "values", "with"].any fun name => decide (key name = k)

/-- An omitted Array.prototype property takes priority over Object.prototype.
Keep it opaque even if code tries to install a property further up the
chain. On other receivers inherited writable methods can be shadowed. -/
def hiddenRootKey (k : Key) := intrinsic k || arrayIntrinsic k

def fromRoot (m : Module) (h : Heap) (id : Nat) (k : Key) : Option Bool := do
  if arrayIntrinsic k then
    if ← walk h (Module.arrayProto m) (some id) h.nodes.length then return true
  if intrinsic k then walk h 0 (some id) h.nodes.length else some false

def readMissing (m : Module) (s : World) (id : Nat) (k : Key) : Action Val :=
  match fromRoot m s.heap id k with
  | none => .blocked "invalid prototype path"
  | some false => pure .undef
  | some true =>
    if k = legacyKey then
      match s.heap.node id with
      | none => .blocked "missing receiver"
      | some o => pure (encode o.prototype)
    else .blocked "intrinsic property"

def readDescriptor (receiver : Val) (d : Descriptor) : Action Val :=
  match d with
  | .data v .. => pure v
  | .accessor none .. => pure .undef
  | .accessor (some getter) .. => .send (.invoke getter receiver [])

def readOwn (id : Nat) (d : Descriptor) : Action Val := readDescriptor (.object id) d

/-- A missing key that Function.prototype could supply requires the
virtual descriptor lookup. A concrete own property takes priority. -/
def hiddenFunctionKey (h : Heap) (id : Nat) (k : Key) : Bool :=
  if ((h.node id).bind (·.own k)).isSome then false else
    match k with
    | .symbol _ => true
    | .string _ =>
      ["apply","bind","call","arguments","caller","constructor","toString","__proto__",
       "name","length"].any fun x => decide (key x = k)

def inheritedMethod (m : Module) (k : Key) : Action Val :=
  match Module.functionMethod m k with
  | some id => pure (.object id)
  | none => .blocked "function property"

/-- Most function objects use the compact default representation. Class
constructors and wrappers also have an explicit, mutable prototype chain.
An inherited method can be shadowed by an earlier class in that chain. -/
def compact (h : Heap) (i : Nat) : Bool :=
  (h.node i).any (fun o => o.prototype == some 0)

theorem compact_path {h : Heap} {i : Nat}
    (regular : Proxy.exotic h i = false) (root : compact h i = true) (k : Key) :
    Proxy.barrier h i k = none := by
  unfold compact at root
  cases node : h.node i with
  | none => rw [node] at root; cases root
  | some o =>
    rw [node] at root
    exact Proxy.root_path regular node root k

def functionDefault (m : Module) (k : Key) : Option Descriptor :=
  if k = key "name" then some (.data (text []) false false true)
  else if k = key "length" then some (.data (num 0) false false true)
  else if k = hasInstanceKey then some (.data (.object (Module.instanceMethod m)) false false false)
  else (Module.functionMethod m k).map fun id => .data (.object id) true false true

/-- Search for a potentially virtual property before falling back to
Function.prototype. Outer none denotes an unrepresented descriptor.
An absent result is justified only by reaching the end of the chain. -/
def special (m : Module) (h : Heap) (k : Key) : Nat → Option Nat → Option (Option Descriptor)
  | _, none => some none
  | 0, _ => none
  | n+1, some i => do
    let o ← h.node i
    if let some d := o.own k then return some d
    if let some fn := Module.callableIn m h i then
      if (Module.callableAt m i).isSome then
        if k = key "name" then return some (.data (text (← fn.functionName)) false false true)
        if k = key "length" then return some (.data (num fn.arity) false false true)
      if fn.functionName.isNone && k == key "name" then none
      else if o.prototype == some 0 then return some (← functionDefault m k)
      else special m h k n o.prototype
    else if i = 0 && intrinsic k || i = Module.arrayProto m && arrayIntrinsic k then none
    else special m h k n o.prototype

def extraProperty (m : Module) (h : Heap) (i : Nat) (k : Key) : Option (Option Descriptor) :=
  if compact h i then (functionDefault m k).map some
  else special m h k h.nodes.length (some i)

def readExtra (m : Module) (h : Heap) (i : Nat) (k : Key) (receiver : Val) : Action Val :=
  match extraProperty m h i k with
  | some (some d) => readDescriptor receiver d
  | some none => pure .undef
  | none => .blocked "function property"

def writeExtra (m : Module) (s : World) (i : Nat) (k : Key) (v receiver : Val)
    (create : Action Val) : Action Val :=
  match extraProperty m s.heap i k with
  | none => .blocked "function property"
  | some (some (.data _ false ..))
  | some (some (.accessor _ none ..)) => stop .typeError
  | some (some (.accessor _ (some setter) ..)) =>
    bind (.send (.invoke setter receiver [v])) fun _ => pure v
  | _ => create

def readAt (m : Module) (id : Nat) (k : Key) : Action Val :=
  .read fun s =>
    -- A statically reserved function identity cannot be allocated as a proxy.
    if let some p := Proxy.readBarrier m s.heap id k then
      .send (.intercept p (.read k (.object id)))
    else
      let ordinary : Action Val :=
        match Objects.search s.heap id k s.heap.nodes.length with
        | none => .blocked "invalid prototype path"
        | some none => readMissing m s id k
        | some (some hit) => readOwn id hit.descriptor
      match Module.callableIn m s.heap id with
      | none => ordinary
      | some fn =>
        if (Module.callableAt m id).isNone && fn.functionName.isSome then
          if hiddenFunctionKey s.heap id k then
            readExtra m s.heap id k (.object id)
          else ordinary
        else if k = key "name" then
          match fn.functionName with
          | some name => pure (text name)
          | none => .blocked "unknown function name"
        else if k = key "length" then pure (num fn.arity)
        else if k = key "prototype" || k = key "isError" then ordinary
        else inheritedMethod m k

def changeProto (m : Module) (s : World) (id : Nat) (v : Val) : Action Val :=
  match decode v with
  | none => pure v
  | some proposed =>
    if Proxy.exotic s.heap id then
      bind (.send (.intercept id (.setPrototype proposed true))) fun _ => pure v
    else if id = Module.arrayProto m && proposed != some 0 then
      .blocked "intrinsic array prototype chain"
    else if proposed.any (Proxy.compactFunction m s.heap) then
      .blocked "prototype is a function"
    else writeResult s v (Objects.Prototypes.Change.update 0 s.heap id proposed)

def writeAt (m : Module) (id : Nat) (k : Key) (v : Val) : Action Val :=
  .read fun s =>
    if let some p := Proxy.barrier s.heap id k then .send (.intercept p (.write k v (.object id) true))
    else
      let hidden := match Module.callableIn m s.heap id with
        | none => false
        | some fn => ((Module.callableAt m id).isSome || fn.functionName.isNone) &&
            k != key "prototype" || hiddenFunctionKey s.heap id k
      if hidden then
        if Module.opaqueFunction m s.heap id then .blocked "function property"
        else writeExtra m s id k v (.object id)
          (writeResult s v (Objects.writeData s.heap k v (.object id)))
      else
        let data := if isArray s.heap id then ArrayStore.write s id k v
          else writeResult s v (Objects.writeData s.heap k v (.object id))
        match Objects.search s.heap id k s.heap.nodes.length with
        | none => .blocked "invalid prototype path"
        | some none =>
          if k = legacyKey then
            match fromRoot m s.heap id k with
            | none => .blocked "invalid prototype path"
            | some true => changeProto m s id v
            | some false => data
          else if (id = 0 && hiddenRootKey k) ||
              (id = Module.arrayProto m && arrayIntrinsic k) then
            .blocked "intrinsic property"
          else data
        | some (some ⟨_,.data _ true ..⟩) => data
        | some (some ⟨_,.data _ false ..⟩)
        | some (some ⟨_,.accessor _ none ..⟩) => stop .typeError
        | some (some ⟨_,.accessor _ (some setter) ..⟩) =>
          bind (.send (.invoke setter (.object id) [v])) fun _ => pure v

def member (base raw : Val) (next : Nat → Key → Action Val) : Action Val :=
  match base with
  | .primitive .null | .primitive .undef => stop .typeError
  | .object id =>
    match propertyKey raw with
    | none => .blocked "property key conversion"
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

def stringMember (s : Values.Text) (raw : Val) (next : Val → Action Val) : Action Val :=
  match (propertyKey raw).bind (stringOwn s) with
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
          if k ≠ legacyKey then .blocked "intrinsic property"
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
  | .hasInstanceSymbol => pure (keyValue hasInstanceKey)
  | .hidden base owner name => Brand.read base owner name
  | .inherited base raw recv => member base raw (superReadAt m recv)
  | .member (.primitive (.text s)) raw => stringMember s raw pure
  | .member base raw => member base raw (readAt m)

def write (m : Module) (ref : Reference) (v : Val) : Action Val :=
  match ref with
  | .localVar x => assignLocal x v
  | .hasInstanceSymbol => stop .typeError
  | .hidden base owner name => Brand.write base owner name v
  | .inherited base raw recv => member base raw (superWriteAt m recv v)
  | .member (.primitive (.text s)) raw => stringMember s raw (fun _ => stop .typeError)
  | .member base raw => member base raw (fun i k => writeAt m i k v)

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

def toKey (value : Val) : Action Key :=
  match propertyKey value with
  | some k => pure k
  | none => .blocked "computed field conversion"

end Act
end JsProof.Flow
