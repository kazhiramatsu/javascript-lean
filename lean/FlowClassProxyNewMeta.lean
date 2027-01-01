import FlowClassProxyNewCall

/-! Metadata queries observe the current revoker cell and the actual
    function object. A failed constructor gate does not fetch
    newTarget.prototype. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10500
namespace JsProof.Test262.ProxyCreate.NewFlow
open Objects
open GeneratorMeta (V key str flag)
open Flow.Linear (effect sequence fetch insist emit machine)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate

def revokerId (i : Nat) : Code ObjectId :=
  (lookupCell i).bind fun c => fetch c.function .done

theorem revoker_id (i s) : Reads s (revokerId i) (s.revokerId i) := by
  rw [revokerId,World.revokerId]
  exact (lookup_cell i s).bind fun c => Reads.take c.function

def builtin : Entity → Code Object
  | .ctor => .done (GeneratorMeta.fn GeneratorMeta.functionProto "Proxy" 2)
  | .factory => .done (GeneratorMeta.fn GeneratorMeta.functionProto "revocable" 2)
  | .revoker i => (revokerId i).bind fun id =>
    .read fun s => fetch (s.core.heap.node id) .done
  | _ => .blocked "expected function object"

theorem builtin_effect (v s) : Reads s (builtin v) (s.builtin v) := by
  cases v with
  | revoker i =>
    rw [builtin,World.builtin]
    exact (revoker_id i s).bind fun id => Reads.take (s.core.heap.node id)
  | _ => rfl

def names (v : Entity) : Code (List Key) :=
  (builtin v).bind fun o =>
    match v with
    | .ctor => .done (o.creationOrder ++ [key "revocable"])
    | _ => .done o.creationOrder

theorem names_effect (v s) : Reads s (names v) (s.names v) := by
  unfold names World.names
  apply (builtin_effect v s).bind
  intro o
  cases v <;> rfl

def order (r : Ref) (xs len name : String) : Code V :=
  .read fun s =>
  insist (s.fresh xs && s.fresh len && s.fresh name) <|
  (resolve r).bind fun v =>
  (names v).bind fun ks => .done (flag (ordered ks))

theorem order_effect (r xs len name s) : Reads s (order r xs len name) (s.order r xs len name) := by
  rw [order,World.order,Reads,effect]
  apply Reads.insist
  apply (resolved r s).bind
  intro v
  exact (names_effect v s).map (k := fun ks => flag (ordered ks))

def checkConstructor (v : Entity) : Code V :=
  .read fun s => insist (s.core.helpers == .ctor) <|
  (shape v).bind fun cap =>
  insist cap.canCall <|
  match cap.gate with
  | .invalidNewTarget => .done (flag false)
  | _ => .blocked "constructor gate succeeded"

theorem constructor_effect (v s) : Reads s (checkConstructor v) (s.helper v) := by
  rw [checkConstructor,World.helper,Reads,effect]
  apply Reads.insist
  apply (shape_effect v s).bind
  intro cap
  apply Reads.insist
  cases cap.gate <;> rfl

def inspect (r : Ref) (kind : ProbeKind) : Code V :=
  (resolve r).bind fun v =>
  match kind with
  | .typeOf => (shape v).bind fun cap => .done cap.typeOf
  | .constructor => checkConstructor v
  | .isExtensible => (builtin v).bind fun o => .done (flag o.extensible)
  | .parent => (builtin v).bind fun o =>
    fetch o.prototype fun i => .done (.object i)
  | .ownPrototype negated => (builtin v).bind fun o =>
    let present := (o.own (key "prototype")).isSome
    .done (flag (if negated then !present else present))
  | .functionTag => (builtin v).bind fun _ => (shape v).bind fun cap =>
    insist cap.canCall (.done (str "[object Function]"))

theorem inspect_effect (r kind s) : Reads s (inspect r kind) (s.inspect r kind) := by
  unfold inspect World.inspect
  apply (resolved r s).bind
  intro v
  cases kind with
  | typeOf => exact (shape_effect v s).map (k := Shape.typeOf)
  | constructor => exact constructor_effect v s
  | isExtensible => exact (builtin_effect v s).map (k := fun o => flag o.extensible)
  | parent =>
    apply (builtin_effect v s).bind
    intro o
    cases o.prototype <;> rfl
  | ownPrototype =>
    apply (builtin_effect v s).bind
    exact fun _ => rfl
  | functionTag =>
    apply (builtin_effect v s).bind
    intro _
    apply (shape_effect v s).bind
    intro cap
    cases cap.canCall <;> rfl

end JsProof.Test262.ProxyCreate.NewFlow
