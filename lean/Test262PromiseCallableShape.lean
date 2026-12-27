import Test262PromiseCallableOrigin

/-!
A non-constructor check observes three independent facts: own prototype, optional Reflect.construct as newTarget, and direct construction. Only the first two have source-supplied Boolean expectations. A read of length before verifyProperty observes the same original descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseCallable
open Values Objects
open GeneratorMeta (World key num functionProto)

def gate (h : World) (id : ObjectId) : Constructors.Gate :=
  if (h.role id).constructible then .proceed else .invalidNewTarget

def helper (h : World) (id : ObjectId) : Option Bool := do
  guard (h.helpers == .ctor && (h.role id).callable)
  let .invalidNewTarget := gate h id | none
  return false

def ownPrototype (h : World) (id : ObjectId) (own : Bool) (expected : Option Bool) : Bool :=
  h.has id (key "prototype") == some own &&
    (match expected with | none => true | some b => helper h id == some b) &&
    !(h.role id).constructible

def precheck (h : World) (id : ObjectId) : Option Nat → Bool
  | none => true
  | some n => (h.data id (key "length")).any (fun v => Properties.same v (num n))

def agrees (h : World) (id : ObjectId) : Test → Bool
  | .extensible => (h.heap.node id).any (fun o => o.extensible)
  | .parent => (h.parent id).any (fun v => Properties.same v (.object functionProto))
  | .ordered => (h.heap.node id).any (fun o => ProxyCreate.ordered o.creationOrder)
  | .nonConstructor own expected => ownPrototype h id own expected
  | .descriptor pre .. => precheck h id pre

variable {h : World} {i : ObjectId} {x : Origin}

theorem Resident.gated (r : Resident h i x) :
    gate h i = .invalidNewTarget ∧
    (∀ e : Properties.Method, gate h i = Constructors.reflectConstructGate .ordinary (.method e)) := by
  rw [gate,r.identity.2.1]
  exact ⟨rfl,fun _ => rfl⟩

theorem Resident.helper_false (r : Resident h i x) (available : h.helpers = .ctor) :
    helper h i = some false := by
  rw [helper,available,r.identity.1,r.gated.1]
  rfl

theorem Resident.noNew (r : Resident h i x) (own : Bool) (expected : Option Bool)
    (enabled : h.helpers = (Test.nonConstructor own expected).requires) :
    ownPrototype h i own expected = true ↔ own = false ∧
      (∀ b, expected = some b → b = false) := by
  unfold ownPrototype
  rw [r.identity.2.2.2,r.identity.2.1]
  cases expected with
  | none =>
    cases own
    · exact ⟨fun _ => ⟨rfl,fun _ h => by cases h⟩,fun _ => rfl⟩
    · exact ⟨(fun h => by cases h),(fun h => by cases h.1)⟩
  | some b =>
    rw [r.helper_false enabled]
    cases own <;> cases b
    · exact ⟨fun _ => ⟨rfl,fun _ h => (Option.some.inj h).symm⟩,fun _ => rfl⟩
    · exact ⟨(fun h => by cases h),(fun h => by cases h.2 true rfl)⟩
    · exact ⟨(fun h => by cases h),(fun h => by cases h.1)⟩
    · exact ⟨(fun h => by cases h),(fun h => by cases h.1)⟩

theorem Resident.length (r : Resident h i x) :
    h.data i (key "length") = some (num x.arity) := by
  rw [World.data,Objects.search,r.own]
  rfl

theorem Resident.preliminary (r : Resident h i x) (n : Nat) :
    precheck h i (some n) = true ↔ num x.arity = num n := by
  rw [precheck,r.length]
  exact Properties.same_iff (num x.arity) (num n)

theorem Resident.layout_checks (r : Resident h i x) :
    agrees h i .extensible = true ∧ agrees h i .parent = true ∧ agrees h i .ordered = true := by
  rw [agrees,agrees,agrees,r.own,r.identity.2.2.1]
  exact ⟨rfl,rfl,rfl⟩

end JsProof.Test262.PromiseCallable
