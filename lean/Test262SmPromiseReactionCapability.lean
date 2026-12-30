import Test262SmPromiseReactionRealm

/-!
Fresh function pairs implement the executor protocol for these constructors. Async.State handles promise settlement and the reaction FIFO. Custom captures have no native destination.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmPromiseReaction
open Objects
open Values (Datum Text)
open GeneratorMeta (V World key num str flag fn hidden link functionProto objectProto)
open PromiseSurface (ctor proto speciesKey access prototypeObject)

inductive Provider where
  | resolving
  | ordinary
  | arrows
  deriving Repr

def Provider.role : Provider → GeneratorMeta.Role
  | .resolving => .builtIn
  | .ordinary => .ordinary
  | .arrows => .method

def Provider.layout (p : Provider) :=
  fn functionProto "" (match p with | .resolving => 1 | _ => 0)

structure Pair where
  resolve : ObjectId
  reject : ObjectId
  deriving Repr

def functions (p : Provider) (w : World) : Pair × World :=
  let (a,t) := w.fresh p.role p.layout
  let (b,u) := t.fresh p.role p.layout
  (⟨a,b⟩,u)

-- With these admitted constructors both arguments are function objects.
-- A second call therefore always encounters initialized slots.
def executor : Option Pair → Pair → Option Pair
  | none, provided => some provided
  | some _, _ => none

def issue (w : World) (provided : Pair) : Option Pair := do
  let cap ← executor none provided
  guard ((w.role cap.resolve).callable && (w.role cap.reject).callable)
  return cap

structure Captured (p : Provider) (w : World) (k : Pair) (u : World) : Prop where
  creation : functions p w = (k,u)
  distinct : k.resolve ≠ k.reject
  callable : (u.role k.resolve).callable = true ∧ (u.role k.reject).callable = true
  filled : issue u k = some k
  repeated : ∀ z, executor (some k) z = none
  saved : ∀ {i o}, w.heap.node i = some o → u.heap.node i = some o

theorem capture (p : Provider) (w : World) :
    Captured p w (functions p w).1 (functions p w).2 := by
  let slot := w.fresh p.role p.layout
  let pair := functions p w
  have separate : pair.1.resolve ≠ pair.1.reject :=
    Nat.ne_of_lt (Heap.node_lt (w.heap.node_allocate p.layout))
  have callable : (pair.2.role pair.1.resolve).callable = true ∧
      (pair.2.role pair.1.reject).callable = true := by
    change (GeneratorMeta.slot pair.1.resolve ((pair.1.reject,p.role) ::
      (pair.1.resolve,p.role) :: w.slots)).callable = true ∧
      (GeneratorMeta.slot pair.1.reject ((pair.1.reject,p.role) ::
        (pair.1.resolve,p.role) :: w.slots)).callable = true
    rw [GeneratorMeta.slot,ite_eq_right separate,GeneratorMeta.slot,ite_eq_left rfl,
      GeneratorMeta.slot,ite_eq_left rfl]
    cases p <;> exact ⟨rfl,rfl⟩
  refine ⟨rfl,separate,callable,?_,fun _ => rfl,
    fun known => Heap.allocate_preserves (Heap.allocate_preserves known p.layout) p.layout⟩
  change (guard (((pair.2.role pair.1.resolve).callable &&
    (pair.2.role pair.1.reject).callable) = true) >>= fun _ => some pair.1) = some pair.1
  rw [callable.1,callable.2]
  rfl

def Route.provider : Route → Provider
  | .custom => .ordinary
  | .borrowed => .resolving

def Route.handlers (r : Route) := functions r.provider r.result.2

-- The custom constructor has no native promise state. Its resolving
-- functions return undefined and ignore their sole argument.
structure Reaction where
  cap : Pair
  destination : Option Nat
  deriving Repr

abbrev State := Async.State Reaction

def OutcomeOf (x : Datum) : Async.Outcome := .fulfilled (.scalar x)
def sourceState (x : Datum) : State := ({} : State).alloc.notify 0 [] (OutcomeOf x)

theorem source_resolved (x : Datum) :
    ({} : State).alloc.settle 0 (OutcomeOf x) = some (sourceState x) ∧
    (sourceState x).lookup 0 = some (.settled (OutcomeOf x)) ∧
    (sourceState x).queue = [] ∧ (sourceState x).unhandled = [] :=
  ⟨Async.State.settle_pending ({} : State).allocated _ rfl,rfl,rfl,rfl⟩

def reserve (r : Route) (s : State) : Reaction × State :=
  let cap := r.handlers.1
  match r with
  | .custom => (⟨cap,none⟩,s)
  | .borrowed => (⟨cap,some s.fresh⟩,s.alloc)

def prepare (r : Route) (x : Datum) := reserve r (sourceState x)

def attach (s : State) (source : Nat) (k : Reaction) := s.subscribe source k

theorem attach_after {s : State} {source : Nat} {out : Async.Outcome}
    (settled : s.lookup source = some (.settled out)) (k : Reaction) :
    attach s source k =
      some {s with queue := s.queue ++ [(k,out)], unhandled := s.unhandled.erase source} :=
  Async.State.subscribe_settled settled k

def queued (r : Route) (x : Datum) : State :=
  let (k,s) := prepare r x
  {s with queue := [(k,OutcomeOf x)]}

theorem deferred (r : Route) (x : Datum) :
    Captured r.provider r.result.2 r.handlers.1 r.handlers.2 ∧
    (prepare r x).2.queue = [] ∧
    (prepare r x).2.lookup 0 = some (.settled (OutcomeOf x)) ∧
    attach (prepare r x).2 0 (prepare r x).1 = some (queued r x) ∧
    (queued r x).unhandled = [] := by
  refine ⟨capture _ _,?_⟩
  cases r <;> exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.SmPromiseReaction
