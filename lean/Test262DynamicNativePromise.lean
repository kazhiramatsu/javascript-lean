import Test262DynamicActiveRealm
import Test262AsyncPromise

/-!
PromiseResolve on a native promise whose constructor is the matching intrinsic returns the original reference. Inspect the inherited constructor and prototype before and after settlement. The helper only models the same-constructor branch with an actual table entry. Any other input is unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicNativePromise
open DynamicActive.Intrinsic (key noGetter realm read)
open Objects (Get)
open Async (State Promise)

-- The heap's object zero is the property projection for an unmodified
-- native promise. The table ID, including its identity across lookups,
-- is separate from this common projection.
def field (owner : Nat) (name : String) : Option Nat := do
  let (.normal (.object id),_) ← read realm owner (key name) | none
  return id

def prototype : Option Nat := (realm.node 0).bind Objects.Object.prototype

def sameConstructor (id : Nat) : Option Nat := do
  let 4 ← field 0 "constructor" | none
  return id

def resolve {α : Type} (s : State α) (id : Nat) : Option Nat := do
  let _ ← s.lookup id
  sameConstructor id

def inspect {α : Type} (s : State α) (id : Nat) (ctor : Bool) : Option Nat := do
  let same ← resolve s id
  guard (same = id)
  let proto ← prototype
  let expected ← field 4 "prototype"
  guard (proto = expected)
  if ctor then
    let 4 ← field 0 "constructor" | none
    pure ()
  return (if ctor then 3 else 2)

structure Intrinsics : Prop where
  constructorRead : Get noGetter realm 0 (key "constructor") (.object 0) 4
    (.normal (.object 4),realm)
  prototypeRead : Get noGetter realm 4 (key "prototype") (.object 4) 4
    (.normal (.object 1),realm)
  thenRead : Get noGetter realm 0 (key "then") (.object 0) 4
    (.normal (.object 3),realm)
  parent : prototype = some 1

theorem native : Intrinsics :=
  ⟨Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,Objects.get_iff.mpr rfl,rfl⟩

structure Observed {α : Type} (s : State α) (id : Nat) : Prop where
  existsSlot : ∃ p, s.lookup id = some p
  projection : Intrinsics
  reuses : resolve s id = some id
  checked : ∀ ctor, inspect s id ctor = some (if ctor then 3 else 2)

theorem available {α : Type} {s : State α} {id p}
    (h : s.lookup id = some p) : Observed s id := by
  have resolved : resolve s id = some id := by rw [resolve,h]; rfl
  refine ⟨⟨p,h⟩,native,resolved,?_⟩
  intro ctor
  unfold inspect
  rw [resolved,Option.bind_eq_bind,Option.bind_some]
  have self : guard (f := Option) (id = id) = some () := by
    unfold guard; rw [ite_eq_left rfl]; rfl
  rw [self]
  cases ctor <;> rfl

theorem absent {α : Type} {s : State α} {id}
    (h : s.lookup id = none) : resolve s id = none := by
  rw [resolve,h]; rfl

end JsProof.Test262.DynamicNativePromise
