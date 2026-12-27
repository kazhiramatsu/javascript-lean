import Test262EnumerateWorld

/-!
Prepare a receiver in source order. Array elisions produce absent own
properties. Method bodies used as data are opaque function identities.
Only declared getter bodies can execute during enumeration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def allocate (h : World) (o : Object) : V × World :=
  let (i,t) := h.allocate o
  (.object i,t)

def Member.eval (h : World) : Member → Option (Descriptor × World)
  | .data a => do return (.fresh (← a.eval h),h)
  | .function =>
    let (i,t) := newFunction h none
    some (.fresh (.object i),t)
  | .getter action =>
    let (i,t) := newFunction h (some action)
    some (.accessor (some i) none true true,t)

def writeMembers (i : ObjectId) (h : World) : List (Label × Member) → Option World
  | [] => some h
  | (label,value)::rest => do
    let (k,h) ← label.eval h
    let (d,h) ← value.eval h
    let o ← h.node i
    writeMembers i (h.setNode i (o.put k d)) rest

def slots (h : World) : List (Option Atom) → Option Arrays.Slots
  | [] => some []
  | none::as => do return none :: (← slots h as)
  | some a::as => do return some (← a.eval h) :: (← slots h as)

def Input.eval (h : World) : Input → Option (V × World)
  | .simple a => do return (← a.eval h,h)
  | .record fields => do
    let (i,t) := h.allocate {}
    return (.object i,← writeMembers i t fields)
  | .create x => do
    let i ← resolve h x
    return allocate h {prototype := some i}
  | .array items => do
    let o ← Arrays.literal factory.prototype (← slots h items)
    let (i,t) := h.allocate o
    return (.object i,{t with extra := brand i t.extra})
  | .symbol =>
    let id := h.extra.nextSymbol
    some (.symbol id,{h with extra := {h.extra with nextSymbol := id+1}})
  | .string units => do
    let (.normal i,t) ← box h (.primitive (.text units)) | none
    return (.object i,t)

def patchFields (h : World) (p : Patch) : Option (Objects.Properties.Fields × World) := do
  let (getter,h) := match p.getter with
    | none => (none,h)
    | some g =>
      let (i,t) := newFunction h (some g)
      (some (some i),t)
  let (setter,h) := if p.setter then
    let (i,t) := newFunction h none
    (some (some i),t)
    else (none,h)
  let value ← match p.value with
    | none => pure none
    | some a => do pure (some (← a.eval h))
  let d : Objects.Properties.Fields := ⟨p.enumerable,p.configurable,value,p.writable,getter,setter⟩
  guard d.valid
  return (d,h)

def validArrayChange (o : Object) (k : Key) (d : Objects.Properties.Fields) : Option Unit := do
  if k = Assign.lengthKey then
    let some (.primitive (.number n)) := d.value | none
    let (before,_) ← Arrays.lengthOf o
    let after ← Arrays.asLength n
    guard (before ≤ after && n = Values.Number.ofNat after)
  else if let some index := k.arrayIndex then
    let (length,_) ← Arrays.lengthOf o
    guard (index < length)

def install (h : World) (i : ObjectId) (k : Key) (d : Objects.Properties.Fields) :
    Option World := do
  if h.extra.arrays.contains i then validArrayChange (← h.node i) k d
  let (.normal _,t) ← Objects.Properties.applyOne .object h i k d | none
  return t

def setField (h : World) (i : ObjectId) (k : Key) (v : V) : Option World := do
  -- Function.prototype also has restricted accessor names in an intact realm.
  guard (k ≠ key "__proto__" ∧ k ≠ key "caller" ∧ k ≠ key "arguments")
  if h.extra.arrays.contains i then
    guard (k ≠ Assign.lengthKey)
    validArrayChange (← h.node i) k { value := some v }
  let ignore : Calls Context := fun _ _ _ h => (.normal .undef,h)
  let (.normal true,t) ← Objects.set ignore h i k v (.object i) h.nodes.length | none
  return t

def removeField (h : World) (i : ObjectId) (k : Key) : Option World := do
  let (.normal true,t) ← Properties.delete h i k | none
  return t

def modify (h : World) (x : String) (property : Label) (value : Atom) : Option World := do
  let i ← resolve h x
  let (k,t) ← property.eval h
  setField t i k (← value.eval t)

def define (h : World) (x : String) (property : Label) (p : Patch) : Option World := do
  let i ← resolve h x
  let (k,t) ← property.eval h
  let (d,t) ← patchFields t p
  install t i k d

def erase (h : World) (x : String) (property : Label) : Option World := do
  let i ← resolve h x
  let (k,t) ← property.eval h
  removeField t i k
end JsProof.Test262.Enumerate
