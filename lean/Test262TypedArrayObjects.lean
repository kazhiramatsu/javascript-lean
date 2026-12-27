import Test262TypedArrayFamily
import Test262TypedArrayProperty
import Test262TypedArrayConstructorRead

/-! ECMA-262 (2025) §§23.2.6–7. Separate each concrete constructor,
its prototype and the corresponding shared object. Project one key at
a time onto ordinary heap nodes at their original addresses. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayFamily
open Objects TypedArrays TypedArrayBrands

inductive Side where
  | constructor | prototype
  deriving Repr, DecidableEq, Lean.ToExpr

def Side.parent : Side → ObjectId
  | .constructor => abstractId
  | .prototype => prototypeId

def rank : Element → Nat
  | .float64 => 0
  | .float32 => 1
  | .float16 => 2
  | .int32 => 3
  | .int16 => 4
  | .int8 => 5
  | .uint32 => 6
  | .uint16 => 7
  | .uint8 => 8
  | .clamped => 9
  | .bigInt64 => 10
  | .bigUint64 => 11

-- Keep the existing Int8Array address used by testTypedArray.js. The
-- remaining concrete intrinsics occupy a separate range beyond cutoff.
def address : Side → Element → ObjectId
  | .constructor,.int8 => int8Id
  | .constructor,kind => cutoff + rank kind
  | .prototype,kind => cutoff + 12 + rank kind

def firstFresh := cutoff + 24

private def item : List Element → Nat → Option Element
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n+1 => item xs n

private def identify (id : ObjectId) : Option (Side × Element) :=
  if id = int8Id then some (.constructor,.int8)
  else if id < cutoff + 12 then
    (item (Family.elements true .all) (id-cutoff)).map (fun e => (.constructor,e))
  else
    (item (Family.elements true .all) (id-(cutoff+12))).map (fun e => (.prototype,e))

private theorem roundtrip (s : Side) (kind : Element) :
    identify (address s kind) = some (s,kind) := by cases s <;> cases kind <;> rfl

theorem address_unique {s t : Side} {e f : Element} (same : address s e = address t f) :
    s = t ∧ e = f := by
  have eq := roundtrip s e
  rw [same,roundtrip] at eq
  cases eq;exact ⟨rfl,rfl⟩

theorem in_range (s : Side) (e : Element) :
    2 ≤ address s e ∧ address s e < firstFresh ∧
    (address s e = int8Id ∨ cutoff ≤ address s e) := by
  cases s <;> cases e <;> decide

theorem method_disjoint (s : Side) (kind : Element) {entry : Entry} (member : entry ∈ entries) :
    address s kind ≠ entry.id := by
  intro eq
  cases (in_range s kind).2.2 with
  | inl low =>
    have small : entry.id < 3 := by rw [← eq,low];decide
    exact Nat.not_lt.mpr (Nat.le_add_left 3 entry.slot) small
  | inr high =>
    rw [eq] at high
    exact Nat.not_lt.mpr high (Nat.add_lt_add_right (slot_lt member) 3)

def signature (kind : Element) : Properties.Method :=
  ⟨[],kind.name,kind.name,3⟩

inductive Field where
  | width | prototype | constructor | name | length
  deriving Repr, DecidableEq, Lean.ToExpr

def field : Side → Member → Option Field
  | _,.named "BYTES_PER_ELEMENT" => some .width
  | .prototype,.named "constructor" => some .constructor
  | .constructor,.named "prototype" => some .prototype
  | .constructor,.named "name" => some .name
  | .constructor,.named "length" => some .length
  | _,_ => none

def Field.descriptor (kind : Element) : Field → Descriptor
  | .width => .data (number kind.bytes) false false false
  | .prototype => .data (.object (address .prototype kind)) false false false
  | .constructor => .data (.object (address .constructor kind)) true false true
  | .name => .data (string kind.name) false false true
  | .length => .data (number 3) false false true

def own (kind : Element) (s : Side) (key : Member) : Option Descriptor :=
  (field s key).map (Field.descriptor kind)

def shared (s : Side) (key : Member) : Option Descriptor :=
  (TypedArrayProperties.own {} s.parent key).map BuiltinProbe.Cell.descriptor

theorem presence (kind : Element) (s : Side) (key : Member) :
    (own kind s key).isSome = (field s key).isSome := by
  rw [own];cases field s key <;> rfl

theorem symbol_distinct (s : Side) :
    field s .iterator = none ∧ field s .tag = none ∧ field s .species = none :=
  by cases s <;> exact ⟨rfl,rfl,rfl⟩

def project (o : Object) (k : Key) : Option Descriptor → Object
  | none => o
  | some d => o.put k d

def parentNode (s : Side) (key : Member) : Object :=
  project {} (TypedArrayProperties.propertyKey key) (shared s key)

def holderNode (kind : Element) (s : Side) (key : Member) : Object :=
  project {prototype := some s.parent} (TypedArrayProperties.propertyKey key) (own kind s key)

private def roots (s : Side) (key : Member) : List Object :=
  match s with
  | .constructor => [parentNode s key,{}]
  | .prototype => [{},parentNode s key]

private def base (kind : Element) (s : Side) (key : Member) : Heap Unit :=
  ⟨roots s key ++ List.replicate (address s kind - 2) ({} : Object),()⟩

def projection (kind : Element) (s : Side) (key : Member) : Heap Unit :=
  ((base kind s key).allocate (holderNode kind s key)).2

theorem parent_node (kind : Element) (s : Side) (key : Member) :
    (projection kind s key).node s.parent = some (parentNode s key) := by
  cases s <;> rfl

theorem holder_node (kind : Element) (s : Side) (key : Member) :
    (projection kind s key).node (address s kind) = some (holderNode kind s key) := by
  have atId : ((base kind s key).allocate (holderNode kind s key)).1 = address s kind := by
    change (roots s key ++ List.replicate (address s kind - 2) ({} : Object)).length = _
    have two : (roots s key).length = 2 := by cases s <;> rfl
    rw [List.length_append,two,List.length_replicate,Nat.add_sub_of_le (in_range s kind).1]
  have found := Heap.node_allocate (base kind s key) (holderNode kind s key)
  rw [atId] at found
  exact found

theorem prototype_link (kind : Element) (s : Side) (key : Member) :
    (holderNode kind s key).prototype = some s.parent := by
  rw [holderNode]
  cases own kind s key <;> rfl

theorem own_key (kind : Element) (s : Side) (key : Member) :
    (holderNode kind s key).own (TypedArrayProperties.propertyKey key) = own kind s key := by
  rw [holderNode]
  cases own kind s key with
  | none => rfl
  | some d => exact Object.own_put _ _ _

theorem shared_key (s : Side) (key : Member) :
    (parentNode s key).own (TypedArrayProperties.propertyKey key) = shared s key := by
  rw [parentNode]
  cases shared s key with
  | none => rfl
  | some d => exact Object.own_put _ _ _

theorem inherited {s : Side} {key : Member} {descriptor : Descriptor}
    (missing : field s key = none) (found : shared s key = some descriptor) (kind : Element) :
    Search (projection kind s key) (address s kind) (TypedArrayProperties.propertyKey key) 2
      (some ⟨s.parent,descriptor⟩) := by
  refine .parent (holder_node _ _ _) ?_ (prototype_link _ _ _) (.own (parent_node _ _ _) ?_)
  · rw [own_key,own,missing];rfl
  · rw [shared_key,found]

theorem method_read {s : Side} {key : Member} {id : ObjectId}
    (missing : field s key = none)
    (found : shared s key = some (.data (.object id) true false true))
    (kind : Element) (call : Calls Unit) :
    Get call (projection kind s key) (address s kind) (TypedArrayProperties.propertyKey key)
      (.object (address s kind)) 2 (.normal (.object id),projection kind s key) :=
  ⟨_,inherited missing found kind,.data⟩

end JsProof.Test262.TypedArrayFamily
