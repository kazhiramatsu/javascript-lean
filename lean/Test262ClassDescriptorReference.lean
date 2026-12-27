import Test262ClassDescriptorCall

/-!
A reference evaluates its base once and converts the property key before
the read or write. The creation rule retains the full argument list and
the derived class as new.target.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout)
open ClassShape (Name)
open ClassStatic (Kind)
open IntrinsicOwn (Part)
open CompoundAccess (plain constant)
open JsProof.Test262.Runtime (Lexeme)


def fresh (m : Machine) (args : List V) : Option (ObjectId × World) := do
  let c ← m.scope.find "C"
  c.make m.heap args

def Fresh (m : Machine) (args : List V) (id : ObjectId) (t : World) :=
  ∃ c, m.scope.find "C" = some c ∧ Created c m.heap args id t

def Base.eval (m : Machine) : Base → Option (ObjectId × World)
  | .fresh => ClassDescriptor.fresh m []
  | .bound x => do
    let .object id ← ObjectBox.lookup m.heap x | none
    return (id,m.heap)

def Based (m : Machine) (id : ObjectId) (t : World) : Base → Prop
  | .fresh => Fresh m [] id t
  | .bound x => ObjectBox.lookup m.heap x = some (.object id) ∧ t = m.heap

def Reference.eval (m : Machine) (ref : Reference) : Option (ObjectId × Key × World) := do
  let (id,t) ← ref.base.eval m
  let (k,u) ← ref.property.resolve t
  return (id,k,u)

def Resolved (m : Machine) (ref : Reference) (id : ObjectId) (k : Key) (t : World) :=
  ∃ u, Based m id u ref.base ∧ plain.toKey u ref.property.value = some (.normal k,t)

variable {m : Machine} {t : World} {id : ObjectId} {args : List V}
  {k : Key} {ref : Reference} {b : Base}

theorem fresh_iff : fresh m args = some (id,t) ↔ Fresh m args id t := by
  constructor
  · intro ok
    obtain ⟨_,found,made⟩ := unpack ok
    exact ⟨_,found, created_iff.mp made⟩
  · rintro ⟨_,found,made⟩
    exact repack found (created_iff.mpr made)

theorem base_iff : b.eval m = some (id,t) ↔ Based m id t b := by
  cases b with
  | fresh => exact fresh_iff
  | bound x =>
    constructor
    · intro ok
      obtain ⟨v,read,done⟩ := unpack ok
      cases v <;> try cases done
      exact ⟨read,rfl⟩
    · rintro ⟨read,rfl⟩
      exact repack read rfl

theorem resolve_iff : ref.eval m = some (id,k,t) ↔ Resolved m ref id k t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,name,done⟩ := unpack ok
    cases done
    exact ⟨_,base_iff.mp first, ClassShape.resolve_iff.mp name⟩
  · rintro ⟨_,first,name⟩
    exact repack (base_iff.mpr first) (repack (ClassShape.resolve_iff.mpr name) rfl)

def normal {α : Type} (step : Option (Outcome State α)) : Option (α × World) := do
  let (.normal x,t) ← step | none
  return (x,t)

theorem normal_iff {α : Type} {step : Option (Outcome State α)} {x : α} :
    normal step = some (x,t) ↔ step = some (.normal x,t) := by
  constructor
  · intro ok
    obtain ⟨⟨c,_⟩,seen,done⟩ := unpack ok
    cases c <;> cases done
    exact seen
  · intro seen
    exact repack seen rfl
end JsProof.Test262.ClassDescriptor
