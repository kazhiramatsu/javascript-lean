import Test262ResourceConstructRead

/-! Compare the helper's use of a function as newTarget with the
actual new expression. The former constructs an ordinary helper
object. Only the latter installs internal resource slots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.ResourceConstruct
open Objects ResourceStack ResourceBuiltin
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def localOps (k : Family) (h : World) : ConstructorRealm.Ops (Resources.Slots ResourcePromise.Data) :=
  ⟨calls k,fun _ => some ⟨0,1⟩,h.nodes.length⟩

def fallback : ConstructorRealm.Default := fun _ => 4

def instanceObject (k : Family) (h : World) : Option (ObjectId × World) := do
  guard (load k h 2 k.name = some (.object 3))
  let (.normal i,t) ← Resources.construct (localOps k h) k fallback (some 3) h | none
  return (i,t)

theorem constructed {k h i t} (ok : instanceObject k h = some (i,t)) :
    Reads k h 2 k.name (.object 3) ∧
    Resources.Constructed (localOps k h) k fallback 3 h (.normal i,t) := by
  obtain ⟨_,name,last⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨ans,u⟩,run,rest⟩ := Assign.bind_some_iff.mp last
  cases ans <;> cases rest
  exact ⟨load_iff.mp (gate.mp name),Resources.construct_iff.mp run⟩

def typeError (k : Family) (t : World) : Option World := do
  let (e,u) := ResourcePromise.makeError 12 t
  guard (load k u e "constructor" = some (.object 20))
  return u

def methodPath (k : Family) (m : Member) : Constructors.Path :=
  ⟨k.name,["prototype",m.name k]⟩

def methodProbe (k : Family) (m : Member) (h : World) : Option World := do
  guard (root k h)
  guard (load k h 4 (m.name k) = some (.object (m.id k)))
  guard (callable h (m.id k))
  let entry ← Constructors.lookup ResourceMetadata.table (methodPath k m).names
  guard (!Constructors.isConstructor (.method entry))
  -- isConstructor tries Reflect.construct with an ordinary target
  -- and a nonconstructible newTarget. The harness catches TypeError.
  let t := (ResourcePromise.makeError 12 h).2
  guard (load k t 2 "TypeError" = some (.object 20))
  let t := (makeFunction false t).2
  -- The empty object is evaluated even though this constructor
  -- has no named arguments.
  let (i,u) ← instanceObject k (t.allocate plain).2
  guard (load k u i (m.name k) = some (.object (m.id k)))
  typeError k u

theorem attempted {k m h u} (ok : methodProbe k m h = some u) :
    Constructors.PassedProbe ResourceMetadata.table .sameValue (methodPath k m) ∧
    ∃ entry i t,
      Constructors.Binds ResourceMetadata.table (methodPath k m).names entry ∧
      Reads k h 4 (m.name k) (.object (m.id k)) ∧
      Reads k t i (m.name k) (.object (m.id k)) ∧
      ¬ Constructors.Constructible (.method entry) ∧ typeError k t = some u := by
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨entry,hit,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨i,t⟩,_,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,access,last⟩ := Assign.bind_some_iff.mp rest
  exact ⟨⟨entry,false,Constructors.lookup_iff.mp hit,Constructors.helper_false entry,
    Constructors.Probe.asserts_false _⟩,entry,i,t,Constructors.lookup_iff.mp hit,
    load_iff.mp (gate.mp method),load_iff.mp (gate.mp access),Constructors.method_not_constructor _,last⟩

def parent (k : Family) (h : World) (i : ObjectId) : Option V := do
  guard (load k h 2 "Object" = some (.object 15))
  guard (load k h 15 "getPrototypeOf" = some (.object 17))
  let obj ← h.node i
  return .object (← obj.prototype)

def observeAlias (k : Family) (h : World) (name : String) (v : V) : Option World := do
  let t ← GlobalVar.place 2 h (key name) v
  guard (load k t 2 name = some v)
  return t

def run (k : Family) (h : World) : Form → Option World
  | .typeOf => do
    guard (load k h 2 k.name = some (.object 3))
    guard (callable h 3)
    return h
  | .rootProto => do
    guard (load k h 2 k.name = some (.object 3))
    let v ← parent k h 3
    guard (load k h 2 "Function" = some (.object 26))
    guard (load k h 26 "prototype" = some v)
    return h
  | .holderProto => do
    let t ← GlobalVar.introduce 2 h (key "proto")
    guard (root k t)
    let v ← parent k t 4
    let u ← observeAlias k t "proto" v
    guard (load k u 15 "prototype" = some v)
    return u
  | .freshProto => do
    let t ← GlobalVar.introduce 2 h (key "stack")
    let (i,t) ← instanceObject k t
    let u ← observeAlias k t "stack" (.object i)
    let v ← parent k u i
    guard (load k u 3 "prototype" = some v)
    return u
  | .noTarget => do
    guard (load k h 2 "TypeError" = some (.object 20))
    let t := (makeFunction false h).2
    guard (load k t 2 k.name = some (.object 3))
    let (.typeError,u) ← Resources.construct (localOps k t) k fallback none t | none
    typeError k u
  | .probe => do
    guard (load k h 2 k.name = some (.object 3))
    guard (callable h 3)
    let (.normal _,t) ← ConstructorRealm.create (localOps k h) 3 h | none
    return (← instanceObject k t).2
  | .method m => methodProbe k m h

theorem probed (k : Family) :
    let h := realm k
    let t : World := (h.allocate {prototype := some 4}).2
    ConstructorRealm.create (localOps k h) 3 h = some (.normal 28,t) ∧
    t.extra.stacks 28 = none ∧ instanceObject k t = some (29,(Resources.create k 4 t).2) ∧
    (Resources.create k 4 t).2.extra.stacks 29 = some (k,.pending []) := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ResourceConstruct
