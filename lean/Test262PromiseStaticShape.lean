import Test262PromiseStaticEffects

/-!
The script can inspect the inherited constructor, prototype membership, the captured executor and counter, and the names and arities of both resolving functions. A same-realm Promise.resolve applied to the previous result preserves the world and returns exactly that promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseStatic
open Values (Number)
open PromiseTry (State Recorded verify inspect counter)
open AsyncPromiseTry (Family)

def Signature.compare (actual expected : Signature) : List Bool :=
  [decide (actual.kind = expected.kind),decide (actual.name = expected.name),
    decide (actual.arity = expected.arity)]

def Signature.correct (expected : Signature) : Prop :=
  expected.kind = functionTag ∧ expected.name = [] ∧ expected.arity = 1

theorem arity_exact (arity : Nat) (small : arity ≤ 2^53) :
    Number.ofNat arity = Number.ofNat 1 ↔ arity = 1 :=
  ⟨Number.natural_injective small (by decide),congrArg Number.ofNat⟩

theorem Resolver.checked (r : Resolver) (expected : Signature) :
    (r.metadata.compare expected).all id = true ↔ expected.correct := by
  change (decide (r.metadata.kind = expected.kind) && (decide (r.metadata.name = expected.name) &&
    (decide (r.metadata.arity = expected.arity) && true))) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_true,decide_eq_true_eq,decide_eq_true_eq,
    decide_eq_true_eq]
  constructor
  · rintro ⟨k,n,a⟩
    exact ⟨k.symm,n.symm,a.symm⟩
  · rintro ⟨k,n,a⟩
    exact ⟨k.symm,n.symm,a.symm⟩

def nativeChecks (k : Family) (prototype : Bool) : List Bool :=
  PromiseTry.onChain k .base ::
    (if prototype then [decide ((PromiseTry.prototypes k).head? = some .base)] else [])

theorem native_iff (k : Family) (prototype : Bool) :
    (nativeChecks k prototype).all id = true ↔ k.instanceOf .base = true ∧
      (prototype = true → k = .base) := by
  cases k <;> cases prototype <;> decide

def Check.valid : Check → Bool
  | .fields a b => decide (a.arity ≤ 2^53) && decide (b.arity ≤ 2^53)
  | .counted _ _ c => decide (c.count ≤ 2^53)
  | .identity n => decide (n ≤ 2^53)
  | _ => true

def samePromise (b : Reply) : List Bool :=
  match PromiseMethod.immediate b.state.world false (.promise b.promise) with
  | some (id,_) => [decide (id = b.promise)]
  | none => [false]

theorem samePromise_checked (b : Reply) : samePromise b = [true] := by
  unfold samePromise
  rw [reusable]
  change [decide (b.promise = b.promise)] = _
  rw [decide_eq_true rfl]

def Check.tests (b : Reply) : Check → List Bool
  | .native _ proto => nativeChecks b.family proto
  | .counted _ p c =>
    if b.members.isSome then [false] else inspect b.family p ++ counter b.state c
  | .identity _ => samePromise b
  | .member _ p =>
    match b.members with
    | some r => if r.promise = b.promise then inspect b.family p else [false]
    | none => [false]
  | .fields a z =>
    match b.members with
    | some r => r.resolve.metadata.compare a ++ r.reject.metadata.compare z
    | none => [false]

def Properties (b : Reply) : Check → Prop
  | .native _ proto => b.family.instanceOf .base = true ∧ (proto = true → b.family = .base)
  | .counted _ p c => b.members = none ∧ PromiseTry.Correct b.family p ∧
      b.state.count = c.count ∧ PromiseTry.typeOf b.state.saved = c.kind
  | .identity _ => PromiseMethod.immediate b.state.world false (.promise b.promise) =
      some (b.promise,b.state.world)
  | .member _ p => ∃ r, b.members = some r ∧ r.promise = b.promise ∧ PromiseTry.Correct b.family p
  | .fields a z => ∃ r, b.members = some r ∧ a.correct ∧ z.correct

theorem Check.properties (c : Check) (b : Reply) (last : State)
    (valid : c.valid = true) (bounded : b.state.count ≤ 2^53)
    (tested : Recorded b.state (c.tests b) last) : Properties b c := by
  have accepted := tested.accepted
  cases c with
  | native _ proto => exact (native_iff _ proto).mp accepted
  | counted _ p cap =>
    rw [tests] at accepted
    cases shape : b.members with
    | some r => rw [shape] at accepted; cases accepted
    | none =>
      rw [shape] at accepted
      change (inspect b.family p ++ counter b.state cap).all id = true at accepted
      rw [List.all_append] at accepted
      obtain ⟨ctor,seen⟩ := Bool.and_eq_true_iff.mp accepted
      exact ⟨shape,(PromiseTry.inspect_iff _ _).mp ctor,
        (PromiseTry.counter_iff _ _ bounded (of_decide_eq_true valid)).mp seen⟩
  | identity => exact reusable _ _
  | member _ p =>
    rw [tests] at accepted
    cases shape : b.members with
    | none => rw [shape] at accepted; cases accepted
    | some r =>
      rw [shape] at accepted
      change (if r.promise = b.promise then inspect b.family p else [false]).all id = true at accepted
      by_cases object : r.promise = b.promise
      · rw [ite_eq_left object] at accepted
        exact ⟨r,shape,object,(PromiseTry.inspect_iff _ _).mp accepted⟩
      · rw [ite_eq_right object] at accepted
        cases accepted
  | fields a z =>
    rw [tests] at accepted
    cases shape : b.members with
    | none => rw [shape] at accepted; cases accepted
    | some r =>
      rw [shape] at accepted
      change (r.resolve.metadata.compare a ++ r.reject.metadata.compare z).all id = true at accepted
      rw [List.all_append] at accepted
      obtain ⟨ra,rz⟩ := Bool.and_eq_true_iff.mp accepted
      exact ⟨r,shape,(r.resolve.checked a).mp ra,
        (r.reject.checked z).mp rz⟩

end JsProof.Test262.PromiseStatic
