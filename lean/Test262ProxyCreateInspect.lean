import Test262ProxyCreateCalls

/-!
Typeof reads capability directly. Built-in metadata follows function creation order.
Full helper probes execute on the allocated revoker and retain the changed heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def World.revokerId (s : World) (i : Nat) : Option ObjectId := do
  let c ← cell s.cells i
  c.function

-- The only metadata projections are extensibility, the function parent,
-- the absence of an own prototype and relative creation order of the two
-- standard function fields. Proxy.revocable follows those fields.
def World.builtin (s : World) : Entity → Option Object
  | .ctor => some (GeneratorMeta.fn GeneratorMeta.functionProto "Proxy" 2)
  | .factory => some (GeneratorMeta.fn GeneratorMeta.functionProto "revocable" 2)
  | .revoker i => do s.core.heap.node (← s.revokerId i)
  | _ => none

def World.names (s : World) (v : Entity) : Option (List Key) := do
  let o ← s.builtin v
  if let .ctor := v then return o.creationOrder ++ [key "revocable"]
  return o.creationOrder

def position (key : Key) : List Key → Option Nat
  | [] => none
  | k :: tail => if key = k then some 0 else (position key tail).map Nat.succ

def ordered (keys : List Key) : Bool :=
  match position (key "length") keys, position (key "name") keys with
  | some len, some name => name == len + 1
  | _,_ => false

def World.order (s : World) (r : Ref) (keys len name : String) : Option V := do
  guard (s.fresh keys && s.fresh len && s.fresh name)
  return flag (ordered (← s.names (← s.resolve r)))

def Shape.gate (cap : Shape) : Constructors.Gate :=
  if cap.canConstruct then .proceed else .invalidNewTarget

theorem method_gate (m : JsProof.Test262.Properties.Method) :
    Shape.callable.gate = Constructors.reflectConstructGate .ordinary (.method m) := rfl

def World.helper (s : World) (v : Entity) : Option V := do
  guard (s.core.helpers == .ctor)
  let cap ← s.shape v
  guard cap.canCall
  let .invalidNewTarget := cap.gate | none
  -- The preliminary IsConstructor test fails. Reflect.construct does
  -- not consult newTarget.prototype on this path.
  return flag false

def World.inspect (s : World) (r : Ref) (kind : ProbeKind) : Option V := do
  let v ← s.resolve r
  match kind with
  | .typeOf => return (← s.shape v).typeOf
  | .constructor => s.helper v
  | .isExtensible => return flag (← s.builtin v).extensible
  | .parent =>
    let some i := (← s.builtin v).prototype | none
    return .object i
  | .ownPrototype negated =>
    let o ← s.builtin v
    let present := (o.own (key "prototype")).isSome
    return flag (if negated then !present else present)
  | .functionTag =>
    let _ ← s.builtin v
    guard (← s.shape v).canCall
    return str "[object Function]"

def verify (s : World) (r : Ref) (k : Key) (q : Probe) :
    Option (ObjectId × Descriptor × World) := do
  let .revoker i ← s.resolve r | none
  let id ← s.revokerId i
  let (d,t) ← q.run s.core id k
  return (id,d,{s with core := t})

theorem verified {s r i k q d t} (ok : verify s r k q = some (i,d,t)) :
    ∃ j, s.resolve r = some (.revoker j) ∧ s.revokerId j = some i ∧
      GeneratorMeta.Probed s.core i k q d t.core ∧ t.cells = s.cells ∧ t.vars = s.vars := by
  rw [verify] at ok
  obtain ⟨rev,found,ok⟩ := unpack ok
  cases rev with
  | revoker j =>
    obtain ⟨id,identity,ok⟩ := unpack ok
    obtain ⟨⟨desc,core⟩,tested,ok⟩ := unpack ok
    cases ok
    exact ⟨j,found,identity,GeneratorMeta.probed tested,rfl,rfl⟩
  | _ => cases ok

theorem helper_gate {s : World} {v answer} (hit : s.helper v = some answer) :
    s.core.helpers = .ctor ∧ s.shape v = some .callable ∧ answer = flag false ∧
      ∃ cap, s.shape v = some cap ∧ cap.canCall = true ∧ cap.gate = .invalidNewTarget := by
  rw [World.helper] at hit
  obtain ⟨_,allowed,hit⟩ := unpack hit
  obtain ⟨cap,shape,hit⟩ := unpack hit
  cases cap with
  | ordinary | constructor => cases hit
  | callable =>
    cases hit
    exact ⟨eq_of_beq (guarded allowed),shape,rfl,.callable,shape,rfl,rfl⟩
end JsProof.Test262.ProxyCreate
