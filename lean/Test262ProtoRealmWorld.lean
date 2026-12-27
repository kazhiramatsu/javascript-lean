import Test262ProtoRealmConstruct

/-!
One creation of the foreign global and one ordinary newTarget. The
environment prevents declaration collisions and requires the right role
at each use, including the buffer and cleanup function inputs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Slot where
  | realm
  | actor
  | buffer (shared : Bool)
  | cleanup
  | bound
  | proxy
  | generator (creator : Origin)
  | reserved
  | product (v : Product)
  deriving Repr

structure Entry where
  name : String
  lexical : Bool
  slot : Slot
  deriving Repr

structure World where
  created : Bool := false
  actor : Option Actor := none
  entries : List Entry := []
  next : Nat := 1
  deriving Repr

def lookupName (x : String) : List Entry → Option Entry
  | [] => none
  | e::es => if x = e.name then some e else lookupName x es

def World.get (h : World) (x : String) : Option Slot :=
  (lookupName x h.entries).map Entry.slot

def World.add (h : World) (x : String) (lexical : Bool) (v : Slot) : Option World := do
  guard (h.get x).isNone
  return {h with entries := ⟨x,lexical,v⟩::h.entries}

def World.origin (h : World) : Source → Option Origin
  | .current => some .current
  | .globalOf x => do
    let .realm ← h.get x | none
    return .foreign

def World.start (h : World) (x : String) (lexical : Bool) : Option World := do
  guard (!h.created)
  let t ← h.add x lexical .realm
  return {t with created := true}

def World.install (h : World) (x : String) (lexical : Bool) (r : Source) : Option World := do
  guard h.actor.isNone
  let origin ← h.origin r
  let t ← h.add x lexical .actor
  return {t with actor := some ⟨origin,.object h.next⟩, next := h.next+1}

def World.aux (h : World) (x : String) (lexical : Bool) (q : Aux) : Option World := do
  let slot ← match q with
    | .reserve => some Slot.reserved
    | .cleanup => some .cleanup
    | .buffer s => some (.buffer s)
    | .bound => some .bound
    | .proxy => some .proxy
    | .generator r => (h.origin r).map Slot.generator
  h.add x lexical slot

def World.newTarget (h : World) (x : String) : Option Actor := do
  let .actor ← h.get x | none
  h.actor

def Input.value (next : Nat) : Input → V
  | .literal v => .primitive v.value
  | .symbol => .symbol next
  | .object => .object next

def World.changed (h : World) (a : Actor) (v : V) : World :=
  {h with actor := some (a.update v), next := h.next+1}

def World.callee (h : World) (x : String) : Option Callee := do
  if let some tag := Intrinsic.global x then return .builtin tag
  match ← h.get x with
  | .bound => return .bound
  | .proxy => return .proxy
  | .generator r => return .generator r
  | _ => none

def World.inputs (h : World) : Argument → Option Inputs
  | .empty => some .empty
  | .length n => some (.length n)
  | .strings a b => some (.strings a b)
  | .yearMonth y m => some (.yearMonth y m)
  | .emptyArray => some .emptyArray
  | .emptyObject => some .emptyObject
  | .executor => some .executor
  | .callback x => do
    let .cleanup ← h.get x | none
    return .callback
  | .view x => do
    let .buffer shared ← h.get x | none
    return .view shared

def World.plan (h : World) : Operation → Option Plan
  | .reflect x args => do prepare (← h.callee x) (← h.inputs args)
  | .fromEmpty => some .fromEmpty
  | .ofThree x y z => some (.ofThree x y z)

def save (x : String) (result : Product) : List Entry → Option (List Entry)
  | [] => none
  | e::es => do
    if x = e.name then
      match e.slot with
      | .reserved | .product _ => return {e with slot := .product result}::es
      | _ => none
    return e::(← save x result es)

def World.bind (h : World) (dest : Destination) (x : String) (result : Product) :
    Option World := do
  let t ← match dest with
    | .create lexical => h.add x lexical (.product result)
    | .overwrite => (save x result h.entries).map (fun ns => {h with entries := ns})
  return {t with next := h.next + 1}

def World.expected (h : World) : Expected → Option Link
  | .intrinsic r x => do return .intrinsic (← h.origin r) (← Intrinsic.global x)
  | .selected x => do
    if let some f := Intrinsic.global x then return .intrinsic .current f
    match ← h.get x with
    | .generator r => return .intrinsic r .generatorFunction
    | .actor =>
      let some a := h.actor | none
      let .object id := a.current | none
      return .supplied id
    | _ => none
end JsProof.Test262.ProtoRealm
