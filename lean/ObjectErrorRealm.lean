import ObjectRules

/-! Error identities are realm-qualified. Only the fresh error,
its prototype chain and the constructor properties are observable.
The two disjoint realm slices use the same local object layout. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ErrorRealm

inductive Origin where
  | caller
  | other
  deriving DecidableEq, Lean.ToExpr

inductive Tag where
  | typeError
  | referenceError
  deriving DecidableEq, Lean.ToExpr

structure Fault where
  site : Origin
  kind : Tag
  deriving DecidableEq, Lean.ToExpr

abbrev Identity := Origin × ObjectId

def Tag.ctor : Tag → ObjectId
  | .typeError => 5
  | .referenceError => 7

def Tag.proto : Tag → ObjectId
  | .typeError => 4
  | .referenceError => 6

def ctorKey := Key.string [99,111,110,115,116,114,117,99,116,111,114]
def protoKey := Key.string [112,114,111,116,111,116,121,112,101]

def proto (base : ObjectId) (owner : ObjectId) : Object :=
  {prototype := some base, properties := [(ctorKey,.data (.object owner) true false true)]}

def constructorObject (base : ObjectId) (child : ObjectId) : Object :=
  {prototype := some base, properties := [(protoKey,.data (.object child) false false false)]}

def intrinsics : Heap Unit := {extra := (), nodes := [
  {}, {prototype := some 0}, proto 0 3, constructorObject 1 2,
  proto 2 5, constructorObject 3 4, proto 2 7, constructorObject 3 6]}

def newError (k : Tag) : Object := {prototype := some k.proto}

def thrown (k : Tag) := intrinsics.allocate (newError k)
def deny : Calls Unit := fun _ _ _ h => (.typeError,h)

def Fault.identity (e : Fault) : Identity := (e.site,e.kind.ctor)

def Catch (actual : Fault) (expected : Fault) : Prop :=
  ∃ i, intrinsics.node (thrown actual.kind).1 = none ∧
    (thrown actual.kind).2.node (thrown actual.kind).1 = some (newError actual.kind) ∧
    Get deny (thrown actual.kind).2 (thrown actual.kind).1 ctorKey
      (.object (thrown actual.kind).1) 2
      (.normal (.object i),(thrown actual.kind).2) ∧
    (actual.site,i) = expected.identity

theorem inherited (k : Tag) :
    Get deny (thrown k).2 (thrown k).1 ctorKey (.object (thrown k).1) 2
      (.normal (.object k.ctor),(thrown k).2) := by
  cases k <;> exact get_iff.mpr rfl

theorem rigid {e f : Fault} (ok : e.identity = f.identity) : e = f := by
  obtain ⟨r,k⟩ := e
  obtain ⟨s,j⟩ := f
  obtain ⟨sites,tags⟩ := Prod.mk.inj ok
  cases sites
  cases k <;> cases j <;> first | rfl | cases tags

theorem caught_iff {e f : Fault} : Catch e f ↔ e = f := by
  constructor
  · rintro ⟨i,_,_,lookup,eq⟩
    have same := (get_iff.mp lookup).symm.trans (get_iff.mp (inherited e.kind))
    cases same
    exact rigid eq
  · rintro rfl
    exact ⟨_,intrinsics.allocate_fresh _,intrinsics.node_allocate _,inherited _,rfl⟩

theorem wrong_realm {a b : Origin} (diff : a ≠ b) (kind : Tag) :
    ¬ Catch ⟨a,kind⟩ ⟨b,kind⟩ :=
  fun hit => diff (congrArg Fault.site (caught_iff.mp hit))

end JsProof.Objects.ErrorRealm
