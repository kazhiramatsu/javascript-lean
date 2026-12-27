import ObjectDataViewRules
import Test262TypedArrayBrand
import Test262Methods

/-! A closed table for ECMA-262 (2025) §25.3.4. The signature table
coincides with the existing table of built-in methods. Parse-time
lookups use only this short list. The three accessors are distinct
from the data method entries. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.DataViewTable
open Objects DataViews TypedArrayBrands

def suffix : Format → String
  | .bigInt64 => "BigInt64"
  | .bigUint64 => "BigUint64"
  | .float16 => "Float16"
  | .float32 => "Float32"
  | .float64 => "Float64"
  | .int8 => "Int8"
  | .int16 => "Int16"
  | .int32 => "Int32"
  | .uint8 => "Uint8"
  | .uint16 => "Uint16"
  | .uint32 => "Uint32"

def formats : List Format :=
  [.bigInt64,.bigUint64,.float16,.float32,.float64,.int8,.int16,.int32,.uint8,.uint16,.uint32]

def methods : List Operation :=
  formats.map (Operation.mk false) ++ formats.map (Operation.mk true)

def key (op : Operation) := (if op.write then "set" else "get") ++ suffix op.format

def signature (op : Operation) : Properties.Method :=
  ⟨["DataView","prototype"],key op,key op,if op.write then 2 else 1⟩

theorem standard : methods.map signature = Properties.standard "DataView" := by rfl

private def seek (name : String) : List Operation → Option Operation
  | [] => none
  | op :: rest => if key op = name then some op else seek name rest

private theorem sought {op : Operation} {name : String} {xs : List Operation}
    (found : seek name xs = some op) :
    key op = name ∧ signature op ∈ xs.map signature := by
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    rw [seek] at found
    split at found
    · rename_i same;cases found;exact ⟨same,.head _⟩
    · exact ⟨(ih found).1,.tail _ (ih found).2⟩

def lookup (name : String) := seek name methods

theorem exact_name (op : Operation) : lookup (key op) = some op := by
  obtain ⟨write,f⟩ := op
  cases write <;> cases f <;> rfl

theorem lookup_iff {op : Operation} {name : String} :
    lookup name = some op ↔ key op = name := by
  constructor
  · intro found
    exact (sought found).1
  · rintro rfl;exact exact_name _

theorem listed (op : Operation) : signature op ∈ Properties.standard "DataView" := by
  rw [← standard]
  exact (sought (exact_name op)).2

theorem unique {op other : Operation} (same : key op = key other) : op = other :=
  Option.some.inj ((exact_name op).symm.trans (lookup_iff.mpr same.symm))

def accessor : Member → Option Getter
  | .named "buffer" => some .buffer
  | .named "byteOffset" => some .byteOffset
  | .named "byteLength" => some .byteLength
  | _ => none

def accessorKey : Getter → String
  | .buffer => "buffer"
  | .byteOffset => "byteOffset"
  | .byteLength => "byteLength"

theorem accessor_exact (g : Getter) :
    accessor (.named (accessorKey g)) = some g ∧ lookup (accessorKey g) = none :=
  by cases g <;> exact ⟨rfl,rfl⟩

-- The separate namespace is essential. A typed array has its own
-- viewed-buffer slot and does not acquire the DataView brand.
def slots (h : Store) : DataViews.Slots := fun i =>
  match h.node i with
  | some (.allocated (.dataView buffer offset count)) => some ⟨buffer,offset,some count⟩
  | _ => none

theorem slot_iff {h : Store} {id : ObjectId} {v : Slot} :
    slots h id = some v ↔
      ∃ count, v.fixed = some count ∧
        h.node id = some (.allocated (.dataView v.buffer v.offset count)) := by
  constructor
  · intro found
    rw [slots] at found
    cases node : h.node id with
    | none => rw [node] at found;cases found
    | some n =>
      rw [node] at found
      cases n with
      | allocated a =>
        cases a <;> first | cases found;exact ⟨_,rfl,rfl⟩ | cases found
      | _ => cases found
  · rintro ⟨count,eq,node⟩
    rw [slots,node];cases v;cases eq;rfl

theorem disjoint {h : Store} {id : ObjectId} {v : Slot} (has : slots h id = some v) :
    h.slots id = none := by
  obtain ⟨_,_,node⟩ := slot_iff.mp has
  rw [Store.slots,node]

theorem typed_disjoint {h : Store} {id : ObjectId} {v : TypedArrays.View}
    (has : h.slots id = some v) : slots h id = none := by
  cases seen : slots h id with
  | none => rfl
  | some _ => rw [disjoint seen] at has;cases has

theorem allocated (h : Store) (buffer offset count : Nat) :
    slots (h.push (.dataView buffer offset count)) h.next =
      some ⟨buffer,offset,some count⟩ := by rw [slots,fresh_node]

end JsProof.Test262.DataViewTable
