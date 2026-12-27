import Test262PromiseCallableCapture

/-!
The binding is set inside the user function. In the element cases the constructor supplies two no-op functions. NotPromise.resolve is the identity, so the single input's then method executes synchronously and captures the indicated handler. No handler runs. The iteration sentinel is removed at the end, leaving one outstanding element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open Values Objects
open GeneratorMeta (World)

inductive Event where
  | enter
  | capture (index : Nat)
  | provide
  | resolveUndefined
  | readResolve
  | iterator
  | next
  | identity
  | invokeThen
  | done
  deriving Repr, DecidableEq

structure Found where
  world : World
  ledger : PromiseMethod.World
  id : ObjectId
  events : List Event
  remaining : Nat := 0
  deriving Repr

def bind (h : World) (x : Origin) (id : ObjectId) :=
  {h with vars := (x.binding,.object id)::h.vars}

theorem bound (h : World) (x : Origin) (id : ObjectId) :
    (bind h x id).read x.binding = some (.object id) := by
  change GeneratorMeta.resolve x.binding ((x.binding,.object id)::h.vars) = _
  rw [GeneratorMeta.resolve,ite_eq_left rfl]

theorem Resident.bound {h : World} {id : ObjectId} {x : Origin}
    (resident : Resident h id x) : Resident (bind h x id) id x :=
  ⟨resident.role,resident.own⟩

structure Thenable where
  reject : Bool
  deriving Repr

def resolveAs (argument : Thenable) : Thenable := argument

def invokeThen (receiver : Thenable) (args : Arguments) :=
  args.select receiver.reject

theorem identity_then (x : Thenable) (args : Arguments) :
    resolveAs x = x ∧ invokeThen (resolveAs x) args = args.select x.reject := ⟨rfl,rfl⟩

def position (second : Bool) : Nat := if second then 1 else 0

def Origin.path : Origin → List Event
  | .executor => [.enter,.capture 0,.provide,.resolveUndefined]
  | .resolving b => [.enter,.capture (position b)]
  | .element g => [.enter,.provide,.readResolve,.iterator,.next,.identity,.invokeThen,
      .capture (position g.reject),.done]

def beginGroup (h : World) (w : PromiseMethod.World) (g : Group) : Option Found := do
  let (_,created) := create h .executor
  guard executeConstructor.error.isNone
  let remaining := 1
  let events := [Event.enter,.provide,.readResolve,.iterator,.next]
  let input := Thenable.mk g.reject
  let nextPromise := resolveAs input
  let sub := subscribe created 0 g
  let waiting := remaining+1
  let chosen ← invokeThen nextPromise sub.arguments
  let captured := bind sub.world (.element g) chosen.id
  let events := events ++ [.identity,.invokeThen,.capture (position g.reject)]
  return ⟨captured,w,chosen.id,events ++ [.done],waiting-1⟩

def acquire (h : World) (w : PromiseMethod.World) : Origin → Option Found
  | .executor => do
    let (id,during) := create h .executor
    let captured := bind during .executor id
    guard executeConstructor.error.isNone
    return ⟨captured,w,id,[.enter,.capture 0,.provide,.resolveUndefined],0⟩
  | .resolving reject =>
    let native := allocate h w
    let id := native.functions.select reject
    let t := bind native.functions.world (.resolving reject) id
    some ⟨t,native.ledger,id,[.enter,.capture (position reject)],0⟩
  | .element g => beginGroup h w g

def Origin.remaining : Origin → Nat
  | .element _ => 1
  | _ => 0

def Origin.ledger (w : PromiseMethod.World) : Origin → PromiseMethod.World
  | .resolving _ => w.allocate
  | _ => w

structure Captured (h : World) (w : PromiseMethod.World) (x : Origin) (b : Found) : Prop where
  object : Resident b.world b.id x
  binding : b.world.read x.binding = some (.object b.id)
  helpers : b.world.helpers = h.helpers
  path : b.events = x.path
  remaining : b.remaining = x.remaining
  promise : b.ledger = x.ledger w

theorem acquire_total (h : World) (w : PromiseMethod.World) (x : Origin) :
    ∃ b, acquire h w x = some b ∧ Captured h w x b := by
  cases x with
  | executor =>
    let pair := create h .executor
    exact ⟨_,rfl,(created h .executor).bound,bound pair.2 .executor pair.1,rfl,rfl,rfl,rfl⟩
  | resolving reject =>
    let native := allocate h w
    exact ⟨_,rfl,(selected h Origin.resolving reject).bound,
      bound native.functions.world (.resolving reject) (native.functions.select reject),
      rfl,rfl,rfl,rfl⟩
  | element g =>
    let base := (create h .executor).2
    let sub := subscribe base 0 g
    obtain ⟨e,hit,member,_,helpers⟩ := then_argument base 0 g
    let result : Found := ⟨bind sub.world (.element g) e.id,w,e.id,(Origin.element g).path,1⟩
    refine ⟨result,?_,member.bound,bound sub.world (.element g) e.id,helpers,rfl,rfl,rfl⟩
    change (sub.arguments.select g.reject >>= fun part =>
      some (Found.mk (bind sub.world (.element g) part.id) w part.id (Origin.element g).path 1)) =
        some result
    rw [hit]
    rfl

theorem captured {h : World} {w : PromiseMethod.World} {x : Origin} {b : Found}
    (run : acquire h w x = some b) : Captured h w x b := by
  obtain ⟨t,done,ok⟩ := acquire_total h w x
  cases Option.some.inj (done.symm.trans run)
  exact ok

theorem Captured.quiet {h : World} {w : PromiseMethod.World} {x : Origin} {b : Found}
    (ok : Captured h w x b) :
    b.ledger.tasks.queue = w.tasks.queue ∧ b.ledger.tasks.unhandled = w.tasks.unhandled ∧
      b.ledger.claimed = w.claimed := by
  rw [ok.promise]
  cases x <;> exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.PromiseCallable
