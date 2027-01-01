import FlowWorld
import ObjectPrototypeChange
import Test262NumberText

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

def ascii (s : String) : Values.Text := (bytes s).map Char.toNat

def primitiveText : Values.Datum → Option Values.Text
  | .undef => some (ascii "undefined")
  | .null => some (ascii "null")
  | .flag b => some (ascii (if b then "true" else "false"))
  | .text v => some v
  | .big n => some (ascii (toString n))
  | .number n => Test262.NumberText.render n

def propertyKey : Val → Option Key
  | .primitive v => (primitiveText v).map .string
  | .symbol id => some (.symbol id)
  | .object _ => none

def keyValue : Key → Val
  | .string v => text v
  | .symbol id => .symbol id

theorem staticKey (k : Key) : propertyKey (keyValue k) = some k := by
  cases k <;> rfl

/-- Operations with a possible user conversion are explicitly unavailable
until the corresponding call is modelled. Primitive concatenation converts
the non-string operand once. -/
def primitiveBinary (op : Binary) (x y : Val) : Option Reply :=
  match op,x,y with
  | .add,.primitive (.text a),.primitive b => do binary .add (text a) (text (← primitiveText b))
  | .add,.primitive a,.primitive (.text b) => do binary .add (text (← primitiveText a)) (text b)
  | _,_,_ => binary op x y

/-- A lexical reference or a computed property reference. -/
inductive Reference where
  | localVar (name : String)
  | member (base raw : Val)
  deriving Repr, DecidableEq

def Reference.receiver : Reference → Val
  | .localVar _ => .undef
  | .member base _ => base

namespace Act

def complete (s : World) (r : Objects.Outcome Unit Val) : Action Val :=
  .write {s with heap := r.2} (match r.1 with
    | .normal v => pure v
    | .typeError => stop .typeError
    | .throwValue e => stop (.throwValue e))

def writeResult (s : World) (value : Val) : Option (Objects.Outcome Unit Bool) → Action Val
  | none => .blocked "invalid object graph"
  | some r => complete s (Objects.strictResult value r)

/-- Properties supplied by a fresh realm's Object.prototype. On an
ordinary miss their omission cannot justify an undefined answer. -/
def intrinsic (k : Key) : Bool :=
  [ "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
    "toString", "toLocaleString", "valueOf", "__proto__", "__defineGetter__",
    "__defineSetter__", "__lookupGetter__", "__lookupSetter__" ].any
    (fun name => decide (key name = k))

def fromRoot (h : Heap) (id : Nat) (k : Key) : Option Bool :=
  if intrinsic k then walk h 0 (some id) h.nodes.length else some false

def readMissing (s : World) (id : Nat) (k : Key) : Action Val :=
  match fromRoot s.heap id k with
  | none => .blocked "invalid prototype path"
  | some false => pure .undef
  | some true =>
    if k = legacyKey then
      match s.heap.node id with
      | none => .blocked "missing receiver"
      | some o => pure (encode o.prototype)
    else .blocked "intrinsic property"

def readOwn (id : Nat) (d : Descriptor) : Action Val :=
  match d with
  | .data v .. => pure v
  | .accessor none .. => pure .undef
  | .accessor (some getter) .. => .send (.invoke getter (.object id) [])

def readAt (m : Module) (id : Nat) (k : Key) : Action Val :=
  .read fun s =>
    match Module.functionAt m id with
    | some fn =>
      if k = key "name" then pure (text (ascii fn.name))
      else if k = key "length" then pure (num fn.params.length)
      else .blocked "function property"
    | none =>
      match Objects.search s.heap id k s.heap.nodes.length with
      | none => .blocked "invalid prototype path"
      | some none => readMissing s id k
      | some (some hit) => readOwn id hit.descriptor

def changeProto (m : Module) (s : World) (id : Nat) (v : Val) : Action Val :=
  match decode v with
  | none => pure v
  | some proposed =>
    if proposed.any (fun i => (Module.functionAt m i).isSome) then
      .blocked "prototype is a function"
    else writeResult s v (Objects.Prototypes.Change.update 0 s.heap id proposed)

def writeAt (m : Module) (id : Nat) (k : Key) (v : Val) : Action Val :=
  .read fun s =>
    if (Module.functionAt m id).isSome then .blocked "function property"
    else
      let data := writeResult s v (Objects.writeData s.heap k v (.object id))
      match Objects.search s.heap id k s.heap.nodes.length with
      | none => .blocked "invalid prototype path"
      | some none =>
        match fromRoot s.heap id k with
        | none => .blocked "invalid prototype path"
        | some true =>
          if k = legacyKey then changeProto m s id v
          else .blocked "intrinsic property"
        | some false => data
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

def read (m : Module) : Reference → Action Val
  | .localVar x => localValue m x
  | .member base raw => member base raw (readAt m)

def write (m : Module) (ref : Reference) (v : Val) : Action Val :=
  match ref with
  | .localVar x => assignLocal x v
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

end Act
end JsProof.Flow
