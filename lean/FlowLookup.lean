import FlowArrayStore
import FlowPrivate
import FlowProxyPath
import ObjectPrototypeChange
import ObjectStringExotic

/-!
Ordinary property lookup and the virtual descriptors of a fresh realm.
Accessors run through the same request mechanism as function calls.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow
open Objects (Descriptor Found Object)
open Objects.Prototypes (walk encode decode legacyKey)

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

/-- Array.prototype.toString shadows the root method. Its observable
join lookup cannot be replaced by the object brand. -/
def rootMethod (m : Module) (h : Heap) (id : Nat) (k : Key) : Action Val :=
  match Module.objectMethod m k with
  | none => .blocked "intrinsic property"
  | some f =>
    if k = key "toString" &&
        walk h (Module.arrayProto m) (some id) h.nodes.length != some false then
      .blocked "array string conversion"
    else pure (.object f)

def readMissing (m : Module) (s : World) (id : Nat) (k : Key) : Action Val :=
  match fromRoot m s.heap id k with
  | none => .blocked "invalid prototype path"
  | some false => pure .undef
  | some true =>
    if k = legacyKey then
      match s.heap.node id with
      | none => .blocked "missing receiver"
      | some o => pure (encode o.prototype)
    else rootMethod m s.heap id k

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
    | .symbol _ => k == hasInstanceKey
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
        else if k = key "prototype" || k = key "isError" || k = key "valueOf" ||
            k = primitiveKey || k = tagKey then ordinary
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

end Act
end JsProof.Flow
