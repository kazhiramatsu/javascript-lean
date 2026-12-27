import Test262AsyncPromisePrototypeHook

/-!
One-element input and output creation with a throwing setter on the prototype. The group may settle only in the element reaction after the observer has already subscribed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open AsyncPromiseOrder (Group State)
open PromiseMethod (World)

structure Starting where
  heap : Heap
  group : Group
  state : State
  deriving Repr

def beginIndexed (op : Product) (v : Values.Datum) : Option Starting := do
  let edited ← installSetter initial
  let arg ← allocate edited source [.primitive v]
  let (.normal (.primitive x),h) ← get arg source zero | none
  let (_,s) ← AsyncPromiseOrder.collect base op.op [.scalar x]
  return ⟨h,base.makeGroup op.op 1,s⟩

def statusKey := Objects.Key.string [115,116,97,116,117,115]
def valueKey := Objects.Key.string [118,97,108,117,101]
def stateText := Objects.Value.primitive (.text [102,117,108,102,105,108,108,101,100])

def fulfilled (v : Values.Datum) :=
  (({} : Objects.Object).put statusKey (.fresh stateText)).put valueKey (.fresh (.primitive v))

theorem record_fields (v : Values.Datum) :
    (fulfilled v).own statusKey = some (.fresh stateText) ∧
    (fulfilled v).own valueKey = some (.fresh (.primitive v)) ∧
    (fulfilled v).creationOrder = [statusKey,valueKey] := ⟨rfl,rfl,rfl⟩

def cell (v : Values.Datum) : Product → Objects.Value
  | .all => .primitive v
  | .settled => .object record

def prepare (h : Heap) (v : Values.Datum) : Product → Heap
  | .all => h
  | .settled => h.setNode record (fulfilled v)

def materialize (op : Product) (h : Heap) (v : Values.Datum) : Option Heap := do
  let a ← allocate (prepare h v op) result [cell v op]
  let (.absent,t) ← select a | none
  return t

-- The queued job supplies the element's value. Only this first job uses
-- the aggregate route. The later ordinary jobs use their native links.
def singleStep (op : Product) (h : Heap) (s : State) : Option (Heap × State) := do
  let some (_, .fulfilled (.scalar v)) := s.world.tasks.queue.head? | none
  let t ← materialize op h v
  let after ← AsyncPromiseOrder.engine.step s
  return (t,after)

structure Ready where
  heap : Heap
  group : Group
  before : World
  enrolled : World
  world : World
  tail : Nat
  deriving Repr

def Ready.watcher (start : Ready) := start.before.fresh.dest

def subscribe (f : File) (o : Opened) : Option Ready := do
  let (id,w) ← PromiseMethod.chain o.world o.group.cap.dest f.links
  return ⟨o.heap,o.group,o.world,w,w,id⟩

def arm (f : File) (o : Starting) : Option Ready := do
  let (id,w) ← PromiseMethod.chain o.state.world o.group.cap.dest f.links
  let (h,t) ← singleStep f.kind o.heap (o.state.replace w)
  return ⟨h,o.group,o.state.world,w,t.world,id⟩

def File.launch (f : File) : Option Ready := do
  match f.change with
  | .inherited hook => subscribe f (← opening f.kind hook)
  | .indexed v => arm f (← beginIndexed f.kind v)

def fromInput (v : Values.Datum) := protectedHeap.setNode source (occupied (.primitive v))
def output (op : Product) (v : Values.Datum) :=
  (prepare (fromInput v) v op).setNode result (occupied (cell v op))

theorem protected_output (op : Product) (v : Values.Datum) :
    materialize op (fromInput v) v = some (output op v) ∧
    (output op v).extra = [] ∧
    (output op v).node proto = some setterObject ∧
    get (output op v) result zero = some (.normal (cell v op),output op v) ∧
    get (output op v) source zero = some (.normal (.primitive v),output op v) := by
  cases op <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 12000
set_option exponentiation.threshold 4096

theorem input_job (op : Product) (v : Values.Datum) :
    ∃ start l, beginIndexed op v = some start ∧ start.heap = fromInput v ∧
      start.state.listeners = [l] ∧
      l.route = .element start.group 0 ∧
      start.state.world.tasks.queue = [(l.tag,.fulfilled (.scalar v))] ∧
      start.state.world.tasks.lookup start.group.cap.dest = some (.pending []) := by
  cases op <;> exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem own_output (op : Product) (v : Values.Datum) (yes no : PromiseMethod.Handler)
    (chained : Bool) :
    let f : File := ⟨op,.indexed v,yes,no,chained⟩
    ∃ r, f.launch = some r ∧ r.heap = output op v ∧
      r.enrolled.tasks.lookup r.group.cap.dest =
        some (.pending [.reaction r.before.fresh (.thenPair yes no)]) ∧
      r.world.tasks.lookup r.group.cap.dest = some (.settled (.fulfilled (.object result))) ∧
      r.world.tasks.queue = [(.reaction r.before.fresh (.thenPair yes no),
        .fulfilled (.object result))] := by
  cases op <;> cases chained <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromisePrototype
