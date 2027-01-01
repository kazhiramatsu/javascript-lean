import FlowClassPrototypeWalk
import FlowClassProxyGet

/-! A proxy snapshots the target, performs the trap lookup and
    forwards only on absence. After a successful trap, non-extensible
    target invariants are checked in the post-trap world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PrototypeGraph
open Objects (Heap ObjectId Object)
open Objects.Prototypes (replace encode decode)
open ObjectEffect (Code)
open Effect (Implements)

variable {S Q R : Type} {sys : System (Heap S) Q R}
open Objects.Proxies (Hooks)
open Objects.Prototypes (direct finishTrap)
open ObjectEffect (next chain)

structure Methods (S Q R : Type) where
  lookup : ObjectId → Code S Q R (Option ObjectId)
  call : ObjectId → ObjectId → ObjectId → Option ObjectId → Code S Q R Bool

structure Matches (sys : System (Heap S) Q R) (m : Methods S Q R) (hooks : Hooks S) : Prop where
  lookup : ∀ id, Implements sys (m.lookup id)
    (fun h => some (hooks.lookup h id .setPrototype))
  call : ∀ fn id target proto, Implements sys (m.call fn id target proto)
    (fun h => some (hooks.setPrototype h fn id target proto))

variable {m : Methods S Q R} {hooks : Hooks S}

def forward (hooks : Hooks S) (proto : Option ObjectId) (id : ObjectId) : Code S Q R Bool :=
  match proto with
  | none => set id none
  | some p =>
    .read fun h =>
    match hooks.link h p with
    | .ordinary => set id (some p)
    | _ => .blocked "non-ordinary prototype"

theorem forward_iff (hooks : Hooks S) (proto id) :
    Implements sys (forward hooks proto id) (fun h => direct hooks proto h id) := by
  cases proto with
  | none => exact set_iff ..
  | some p =>
    intro h out t
    dsimp only [forward,direct]
    rw [Runs.read_iff]
    cases hooks.link h p with
    | ordinary => exact set_iff ..
    | _ => exact Implements.blocked _

def trap (m : Methods S Q R) (proto : Option ObjectId) (fn id target : ObjectId) : Code S Q R Bool :=
  next (m.call fn id target proto) fun
    | true => ProxyEffect.check target
        (fun o _ => o.extensible || decide (proto = o.prototype)) true
    | false => .done (.normal false)

theorem trap_iff (ok : Matches sys m hooks) (proto fn id target) :
    Implements sys (trap m proto fn id target)
      (fun h => finishTrap target proto (hooks.setPrototype h fn id target proto)) := by
  unfold trap finishTrap
  apply chain (ok.call fn id target proto) (g := fun success after =>
    if success then do
      let o ← after.node target
      Objects.Proxies.checked (o.extensible || decide (proto = o.prototype)) after true
    else some (.normal false,after))
  intro b
  cases b with
  | false => exact Implements.done _
  | true =>
    exact ProxyEffect.check_iff target
      (fun o _ => o.extensible || decide (proto = o.prototype)) true

def internal (hooks : Hooks S) (m : Methods S Q R) (id : ObjectId) (proto : Option ObjectId) :
    Code S Q R Bool :=
  ProxyEffect.dispatch hooks.link id m.lookup (forward hooks proto) (trap m proto)

theorem internal_iff (ok : Matches sys m hooks) (id proto) :
    Implements sys (internal hooks m id proto)
      (fun h => Objects.Prototypes.internalSet hooks h id proto) :=
  ProxyEffect.dispatch_iff hooks .setPrototype id ok.lookup
    (ordinary := direct hooks proto)
    (trapped := fun h fn owner target => finishTrap target proto
      (hooks.setPrototype h fn owner target proto))
    (forward_iff hooks proto) (trap_iff ok proto)

end JsProof.Flow.PrototypeGraph
