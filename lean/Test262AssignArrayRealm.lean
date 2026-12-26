import ObjectArrayAssign
import ObjectProxyAssign
import Test262AssignArrayRead
import Test262PropertyHelper

/-! A pristine realm projected onto numeric and length data properties.
Own array indices are sparse. Absent indexed properties read as undefined.
The Proxy global is present, and the only trap body returns a fixed list.
All creation, target identity and length updates occur before assertions. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayAssignments
open Objects Values

abbrev V := Objects.Value

def Literal.value : Literal → V
  | .number negative n =>
    let x := Number.ofNat n
    .primitive (.number (if negative then x.negate else x))
  | .undef => .undef

structure Proxy where
  proxy : ObjectId
  target : ObjectId
  handler : ObjectId
  method : ObjectId
  keys : List Key

structure State where
  names : List (String × ObjectId) := []
  arrays : List ObjectId := []
  binding : Option Proxy := none
  errors : List ObjectId := []
  invalid : Bool := false

abbrev Realm := Heap State
def initial : Realm := ⟨[],{}⟩

private def modify (h : Realm) (f : State → State) : Realm := {h with extra := f h.extra}

private def invalid {A : Type} (h : Realm) : Outcome State A :=
  (.typeError,modify h fun s => {s with invalid := true})

def rangeError (h : Realm) : V × Realm :=
  let (id,next) := h.allocate {}
  (.object id,modify next fun s => {s with errors := id :: s.errors})

def named (h : Realm) (id : String) : Option ObjectId :=
  (h.extra.names.find? (fun pair => pair.1 == id)).map Prod.snd

def bind (h : Realm) (id : String) (item : ObjectId) : Realm :=
  modify h fun s => {s with names := (id,item) :: s.names}

def isArray (h : Realm) (id : ObjectId) : Bool := h.extra.arrays.contains id

def hooks : Proxies.Hooks State :=
  {Proxies.inert with
    link := fun h id =>
      match h.extra.binding with
      | some b => if id = b.proxy then .live b.target b.handler else .ordinary
      | none => .ordinary
    lookup := fun h handler op =>
      match h.extra.binding with
      | none => invalid h
      | some b =>
        if handler = b.handler then
          match op with
          | .keys => (.normal (some b.method),h)
          | _ => (.normal none,h)
        else invalid h
    keys := fun h method handler target =>
      match h.extra.binding with
      | none => invalid h
      | some b =>
        if handler = b.handler ∧ method = b.method ∧ target = b.target then (.normal b.keys,h)
        else invalid h}

def methods : Assign.Ops State :=
  Arrays.methods (Proxies.methods hooks (fun _ _ _ h => invalid h)) isArray rangeError

def entries : Nat → List Literal → List (Key × Descriptor)
  | _, [] => []
  | n, v :: vs => (Assign.indexKey n,.fresh v.value) :: entries (n+1) vs

def arrayObject (vs : List Literal) : Object :=
  {properties := (Assign.lengthKey,Arrays.lengthDesc vs.length true) :: entries 0 vs}

def ordinary (ps : Fields) : Object :=
  {properties := ps.map (fun p => (p.1,.fresh p.2.value))}

def Input.eval (h : Realm) : Input → Option (ObjectId × Realm)
  | .array vs =>
    let (id,next) := h.allocate (arrayObject vs)
    some (id,modify next fun s => {s with arrays := id :: s.arrays})
  | .object ps => some (h.allocate (ordinary ps))
  | .named name => (ArrayAssignments.named h name).map (fun id => (id,h))

def arguments (h : Realm) : List Input → Option (List V × Realm)
  | [] => some ([],h)
  | arg :: rest => do
    let (id,next) ← arg.eval h
    let (tail,ready) ← arguments next rest
    return (.object id :: tail,ready)

def prepare (h : Realm) (inputs : List Input) : Option (ObjectId × List V × Realm) := do
  let id ← named h "target"
  guard (isArray h id)
  return (id,← arguments h inputs)

def Use.consume (out : Assign.Trace State V) (usage : Use) : Option Realm := do
  let h := out.heap
  guard (!h.extra.invalid)
  match usage,out.result with
  | .throws false,.typeError => return h
  | .throws true,.throwValue (.object id) =>
    guard (h.extra.errors.contains id)
    return h
  | .declare,.normal (.object id) =>
    guard (named h "result").isNone
    return bind h "result" id
  | .store,.normal (.object id) =>
    guard (named h "result").isSome
    return bind h "result" id
  | _,_ => none

def install (h : Realm) (ps : Fields) (keys : List Key) : Realm :=
  let (target,h₁) := h.allocate (ordinary ps)
  let (handler,h₂) := h₁.allocate {}
  let (method,h₃) := h₂.allocate {}
  let (proxy,h₄) := h₃.allocate {}
  let next := modify h₄ fun s => {s with binding := some ⟨proxy,target,handler,method,keys⟩}
  bind next "accordionSource" proxy

-- Only clearing Writable or Configurable on an existing own data
-- property is admitted. These are always permitted descriptor changes.
def lock (h : Realm) (k : Key) (writable : Bool) : Option Realm := do
  let id ← named h "target"
  let o ← h.node id
  let .data v w e c ← o.own k | none
  let d := if writable then Descriptor.data v false e c else .data v w e false
  return h.setNode id (o.put k d)

def read (o : Object) (k : Key) : Option V :=
  match o.own k with
  | none => some .undef
  | some (.data v ..) => some v
  | some (.accessor ..) => none

def same (o : Object) (k : Key) (expected : Literal) : Bool :=
  (read o k).any (fun v => Properties.same v expected.value)

def compareFrom (o : Object) : Nat → List Literal → Bool
  | _, [] => true
  | i, x :: xs => same o (Assign.indexKey i) x && compareFrom o (i+1) xs

def compare (o : Object) (vs : List Literal) : Bool :=
  same o Assign.lengthKey (.number false vs.length) && compareFrom o 0 vs

def observe (h : Realm) (name : String) (ok : Object → Bool) : Option Realm :=
  match named h name with
  | none => none
  | some id =>
    if isArray h id then
      match h.node id with
      | none => none
      | some o => if ok o then some h else none
    else none

def simple (h : Realm) : Statement → Option Realm
  | .declare name arg => do
    guard (named h name).isNone
    let (id,next) ← arg.eval h
    if name = "target" then guard (isArray next id)
    return bind next name id
  | .set name k v => do
    let id ← named h name
    let (.normal true,next) ← methods.write h id k v.value | none
    return next
  | .lock key w => lock h key w
  | .whenProxy => some h
  | .proxy ps keys =>
    if h.extra.binding.isNone then some (install h ps keys) else none
  | .identical => do
    let result ← named h "result"
    let target ← named h "target"
    if result = target then some h else none
  | .same name key x => observe h name (fun o => same o key x)
  | .compare name vs => observe h name (fun o => compare o vs)
  | .invoke .. => none

def step (h : Realm) : Statement → Option Realm
  | .invoke inputs usage => do
    let (target,sources,ready) ← prepare h inputs
    let out ← Assign.run methods ready (.object target) sources
    usage.consume out
  | s => simple h s

end JsProof.Test262.ArrayAssignments
