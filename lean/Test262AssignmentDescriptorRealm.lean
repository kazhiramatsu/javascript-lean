import Test262AssignmentDescriptorRead

/-!
Create data and accessor properties through Object.defineProperty.
The array prototype begins with a writable non-enumerable reduce.
Fresh descriptor objects are allocated before and after assignment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Hooks)

def attributes (h : World) (v : V) (accessor : Bool) : V × World :=
  if accessor then
    let (getter,t) := ObjectBox.generated h v
    let (setter,u) := ObjectBox.generated t .undef
    ObjectBox.literalObject u [(key "get",getter),(key "enumerable",flag false),(key "set",setter)]
  else
    ObjectBox.literalObject h [(key "value",v),(key "enumerable",flag false),
      (key "writable",flag true)]

def define (v : V) (accessor : Bool) : Option (ObjectId × World) := do
  let (id,h) := ObjectBox.initial.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
  let (fields,t) := attributes h v accessor
  let (.normal result,u) ← Objects.Properties.defineProperty .object
    CompoundWrite.descriptorHooks t t.nodes.length (.object id) reduceKey fields | none
  guard (decide (result = .object id))
  return (id,u)

def Setup.create : Setup → Option (ObjectId × World)
  | .array => do
    let id := ObjectBox.Brand.array.prototype
    let (method,h) := ObjectBox.initial.allocate (ObjectBox.functionObject 1)
    let obj ← h.node id
    return (id,h.setNode id (obj.put reduceKey (.data (.object method) true false true)))
  | .data v => define v false
  | .accessor v => define v true

theorem ordinary_array_member (o : Object) (n : Nat) (w : Bool) (d : Descriptor) :
    reduceKey ≠ Assign.lengthKey ∧
    Arrays.defineSlot o n w reduceKey d = some (o.put reduceKey d) := by
  refine ⟨by decide,?_⟩
  apply Arrays.define_slot_iff.mpr
  exact Or.inl ⟨rfl,rfl⟩

def call (id : ObjectId) : Calls State := fun fn receiver args h =>
  if decide (receiver = .object id) && args.length ≤ 1 then
    match ObjectBox.functionResult h fn with
    | some result => (.normal result,h)
    | none => (.throwValue .undef,h)
  else (.throwValue .undef,h)

def hooks (id : ObjectId) : Hooks State :=
  { CompoundAccess.plain with calls := call id }

def Rhs.value (h : World) : Rhs → V × World
  | .function => ObjectBox.generated h .undef
  | .literal v => (v,h)

def action (id : ObjectId) (strict : Bool) (rhs : Rhs) :=
  Objects.Assignment.Property.actions (hooks id) strict (constant (.object id))
    (constant (str "reduce")) fun h =>
      let (v,t) := rhs.value h
      some (.normal v,t)

abbrev objectProto := ObjectBox.Brand.ordinary.prototype

def snapshot (h : World) (target : ObjectId) : Option (ObjectId × World) := do
  let (.normal (.object id),t) ← IntrinsicOwn.getOwnDescriptor h target objectProto reduceKey | none
  return (id,t)

def Snapshot (h : World) (target id : ObjectId) (t : World) : Prop :=
  ∃ o d, h.node target = some o ∧ o.own reduceKey = some d ∧
    IntrinsicOwn.getOwnDescriptor h target objectProto reduceKey = some (.normal (.object id),t) ∧
    IntrinsicOwn.Fresh h t objectProto id d

variable {h t : World} {target id : ObjectId}

theorem snapshot_iff : snapshot h target = some (id,t) ↔ Snapshot h target id t := by
  unfold snapshot
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,get,done⟩ := unpack ok
    cases status <;> try cases done
    rename_i result
    cases result <;> try cases done
    cases node : h.node target with
    | none => rw [IntrinsicOwn.getOwnDescriptor,node] at get;cases get
    | some o =>
      cases own : o.own reduceKey with
      | none => rw [IntrinsicOwn.missing node own] at get;cases get
      | some d =>
        obtain ⟨_,_,actual,fresh⟩ := IntrinsicOwn.returned node own objectProto
        cases Option.some.inj (actual.symm.trans get)
        exact ⟨o,d,node,own,actual,fresh⟩
  · rintro ⟨_,_,_,_,get,_⟩
    exact repack get rfl
end JsProof.Test262.AssignmentDescriptor
