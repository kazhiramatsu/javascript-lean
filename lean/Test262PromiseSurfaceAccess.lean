import Test262PromiseSurfaceCapability

/-!
The constructor probe uses Promise as the newTarget of an ordinary empty function. The separate new Promise statement creates a pending native instance. Generic instance tests and accessors inspect the same heap used for destructive probes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseSurface
open GeneratorMeta (key objectProto functionCtor num str flag)
open Objects (ObjectId Key Descriptor)

def access : Objects.Calls Unit := fun id receiver _ h =>
  if id == getter then (.normal receiver,h) else (.typeError,h)

def get (h : World) (i : ObjectId) (k : Key) : Option V := do
  let (.normal value,_) ← Objects.get access h.heap i k (.object i) 12 | none
  return value

def own (h : World) (i : ObjectId) (k : Key) : Option Descriptor := do
  let o ← h.heap.node i
  o.own k

def accessor (h : World) (setter : Bool) : Option V := do
  let .accessor g s _ _ ← own h ctor speciesKey | none
  return ((if setter then s else g).map Objects.Value.object).getD .undef

def helperTrial (h : World) : Option (Bool × World) := do
  guard (h.helpers == .ctor && (h.role ctor).callable)
  if !(h.role ctor).constructible then return (false,h)
  let .object parent ← get h ctor (key "prototype") | none
  return (true,(h.fresh .plain {prototype := some parent}).2)

structure Start where
  world : World
  data : Option ObjectId := none
  memory : Memory := {}
  capture : Option Pending := none
  deriving Repr

def Pending.start (p : Pending) : Start :=
  {world := p.functions.world,data := some p.promise,memory := p.tasks,capture := some p}

def Pending.bundle (p : Pending) : Start :=
  {world := p.publish.2,data := some p.publish.1,memory := p.tasks,capture := some p}

def Setup.begin (h : World) : Setup → Option Start
  | .bare => some {world := h}
  | .create expected => do
    let (ok,after) ← helperTrial h
    guard (ok == expected && (after.role ctor).constructible)
    return (allocate after {}).start
  | .pending => some (allocate h {}).start
  | .ready n => do
    let p := allocate h {}
    let state ← p.tasks.attempt p.cap (.fulfilled (PromiseMethod.number n))
    return {p.start with memory := state}
  | .bundle => do
    let .object id ← get h ctor (key "withResolvers") | none
    guard (id == factory && (h.role id).callable)
    return (allocate h {}).bundle

def Expr.read (s : Start) : Expr → Option V
  | .literal d => some (.primitive d)
  | .ctor => some (.object PromiseSurface.ctor)
  | .proto => get s.world PromiseSurface.ctor (key "prototype")
  | .instance => s.data.map Objects.Value.object
  | .fromDesc setter => accessor s.world setter
  | .method inst m => do get s.world (← if inst then s.data else some PromiseSurface.proto) (key m.name)
  | .parent => s.world.parent PromiseSurface.proto
  | .objectPrototype => get s.world objectCtor (key "prototype")
  | .species => get s.world PromiseSurface.ctor speciesKey
  | .protoCtor => get s.world PromiseSurface.proto (key "constructor")
  | .toStringTag => get s.world PromiseSurface.proto GeneratorMeta.tag
  | .arity x => do
    let .object i ← x.read s | none
    get s.world i (key "length")
  | .name x => do
    let .object i ← x.read s | none
    get s.world i (key "name")
  | .kind x => do return str (s.world.typeof (← x.read s))
  | .function x => do return flag (← s.world.instanceTest (← x.read s) functionCtor)
  | .inherits x => do return flag (← s.world.instanceTest (← x.read s) objectCtor)

def Check.holds (s : Start) : Check → Bool
  | .same x y => (x.read s).any (fun a => (y.read s).any (Properties.same a))
  | .different x y => (x.read s).any (fun a => (y.read s).any (fun b => !(Properties.same a b)))
  | .order => (s.world.heap.node ctor).any (fun o => ProxyCreate.ordered (names o))

theorem get_species (v : V) (h : Helpers) :
    Objects.get access (initial h).heap ctor speciesKey v 1 = some (.normal v,(initial h).heap) := rfl

theorem helper_constructs :
    helperTrial (initial .ctor) =
      some (true,((initial .ctor).fresh .plain {prototype := some proto}).2) ∧
    Setup.begin (initial .ctor) (.create false) = none ∧
    helperTrial (initial .plain) = none ∧ helperTrial (initial .property) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem constructed_pending :
    ∃ s, Setup.begin (initial .ctor) (.create true) = some s ∧
      s.memory.tasks.lookup 0 = some (.pending []) ∧ s.memory.tasks.queue = [] ∧
      s.memory.tasks.unhandled = [] ∧ s.world.helpers = .ctor := by
  let h := ((initial .ctor).fresh .plain {prototype := some proto}).2
  exact ⟨(allocate h {}).start,rfl,rfl,rfl,rfl,rfl⟩

theorem method_inherited (h : Helpers) (m : Method) :
    let s := (allocate (initial h) {}).start
    (Expr.method true m).read s = some (.object m.id) ∧
    (Expr.method false m).read s = some (.object m.id) ∧
    (Expr.function (.method true m)).read s = some (flag true) := by
  cases m <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.PromiseSurface
