import Test262AsyncGenEnterModel

/-!
A step updates the prototype slot either externally or during
parameter initialization. The allocation step reads it afterwards,
creates an iterator and suspends before executing the body. It also
reads the actual new object's link for the observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGenEnter
open Objects
open GeneratorMeta (V Store)

inductive Source where
  | external (value : V)
  | initializer (rhs actual : V)
  deriving DecidableEq

inductive Event where
  | instantiate
  | put (value : V)
  | initialize (value : V)
  | get (value : V)
  | create (id parent : ObjectId)
  | begin
  deriving DecidableEq

def Source.value (old : V) : Source → V
  | .external x => x
  | .initializer x actual => if actual = .undef then x else old

def Source.bound : Source → Option V
  | .external _ => none
  | .initializer x actual => some (if actual = .undef then x else actual)

def Source.events : Source → List Event
  | .external x => [.put x,.instantiate]
  | .initializer x actual =>
    if actual = .undef then [.instantiate,.put x,.initialize x]
    else [.instantiate,.initialize actual]

structure Entry where
  store : Store
  parameter : Option V
  log : List Event

/-- An external assignment precedes the call. A parameter initializer
executes inside declaration instantiation when the actual is undefined.
There are no subsequent body effects before suspension at start. -/
def enter (h : Store) : Source → Option Entry
  | .external v => do
    let t ← setPrototype h v
    return ⟨t,none,[.put v,.instantiate]⟩
  | .initializer rhs actual =>
    if actual = .undef then do
      let t ← setPrototype h rhs
      pure ⟨t,some rhs,[.instantiate,.put rhs,.initialize rhs]⟩
    else some ⟨h,some actual,[.instantiate,.initialize actual]⟩

def Preserved (h t : Store) : Prop :=
  t.nodes.length = h.nodes.length ∧ ∀ i, i ≠ functionId → t.node i = h.node i

theorem prepared {h old} (ready : Writable h old) (source : Source) :
    ∃ t, enter h source = some ⟨t,source.bound,source.events⟩ ∧
    Writable t (source.value old) ∧ Preserved h t := by
  cases source with
  | external x =>
    obtain ⟨t,write,after,frame⟩ := ready.replace x
    exact ⟨t,by rw [enter,write]; rfl,after,frame⟩
  | initializer x a =>
    by_cases empty : a = .undef
    · obtain ⟨t,write,after,frame⟩ := ready.replace x
      refine ⟨t,?_,?_,frame⟩
      · rw [enter,ite_eq_left empty,write,Source.bound,Source.events,ite_eq_left empty,
          ite_eq_left empty]
        rfl
      · rw [Source.value,ite_eq_left empty]
        exact after
    · refine ⟨h,?_,?_,rfl,fun _ _ => rfl⟩
      · rw [enter,ite_eq_right empty,Source.bound,Source.events,ite_eq_right empty,
          ite_eq_right empty]
      · rw [Source.value,ite_eq_right empty]
        exact ready

inductive Suspension where
  | start
  | asyncStart (requests : List Nat)
  deriving DecidableEq

def initial : Family → Suspension
  | .sync => .start
  | .asyn => .asyncStart []

def instanceObject (p : ObjectId) : Object := {prototype := some p}

structure Observation where
  parameter : Option V
  value : V
  id : ObjectId
  parent : ObjectId
  suspension : Suspension
  log : List Event
  deriving DecidableEq

def invoke (g : Factory) (h : Store) (src : Source) : Option (Observation × Store) := do
  let e ← enter h src
  let v ← saved e.store
  let p := fromConstructor g.family g.source v
  let (i,t) := e.store.allocate (instanceObject p)
  let parent ← observed t i
  return (⟨e.parameter,v,i,parent,initial g.family,e.log ++ [.get v,.create i p,.begin]⟩,t)

def expected (g : Factory) (src : Source) (v : V) (i : ObjectId) : Observation :=
  let p := fromConstructor g.family g.source v
  ⟨src.bound,v,i,p,initial g.family,src.events ++ [.get v,.create i p,.begin]⟩

structure Advanced (h t : Store) (p : ObjectId) : Prop where
  length : t.nodes.length = h.nodes.length + 1
  fresh : h.node h.nodes.length = none
  installed : t.node h.nodes.length = some (instanceObject p)
  preserve : ∀ i, i ≠ functionId → ∀ o, h.node i = some o → t.node i = some o

theorem invoke_exact {h old} (ready : Writable h old) (g : Factory) (src : Source) :
    let v := src.value old
    let p := fromConstructor g.family g.source v
    ∃ t, invoke g h src = some (expected g src v h.nodes.length,t) ∧
      Writable t v ∧ Advanced h t p := by
  obtain ⟨u,first,live,len,preserve⟩ := prepared ready src
  let p := fromConstructor g.family g.source (src.value old)
  let o := instanceObject p
  let t := (u.allocate o).2
  have index : (u.allocate o).1 = h.nodes.length := len
  have installed : t.node h.nodes.length = some o := by
    rw [← index]
    exact Heap.node_allocate u o
  have probe : observed t h.nodes.length = some p := by
    rw [observed,installed]
    rfl
  refine ⟨t,?_,?_,?_,?_,installed,?_⟩
  · rw [invoke,first]
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [live.read]
    change (observed t (u.allocate o).1 >>= _) = _
    rw [index,probe]
    rfl
  · obtain ⟨f,node,slot⟩ := live
    exact ⟨f,Heap.allocate_preserves node o,slot⟩
  · change (u.nodes ++ [o]).length = _
    rw [List.length_append,len]
    rfl
  · exact Heap.allocate_fresh h o
  · intro i ne a existsA
    exact Heap.allocate_preserves ((preserve i ne).trans existsA) o

end JsProof.Test262.AsyncGenEnter
