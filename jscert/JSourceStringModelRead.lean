import JSourceStringModelHeap

/-! Classify the actual key in each successful Test262 read. A fresh
ordinary field is allowed to shadow an out-of-range index. An in-range
write is impossible. This preserves the optional write and its value. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)

variable {i : Nat} {p : Setup} {d : Datum} {name : Text}

/-- The same UTF-16 observation has a corresponding signed index rule
exactly in the stated window. Outside it only the Test262 properties
of this record are used. -/
structure ByteIndex.Indexed (p : Setup) (i : Nat) (d : Datum) : Prop where
  separate : ByteIndex.Unwritten p i
  expected : d = ByteIndex.element p.text i
  actual : JsProof.Test262.StringExotic.read p.after (Assign.indexKey i) = some (.primitive d)
  descriptor : ∃ o, p.after.node freshId = some o ∧
    o.own (Assign.indexKey i) = StringIndex.property p.text (Assign.indexKey i)
  present : ∀ h : i < p.text.length,
    Probed p.text ((Nat.toDigits 10 i).map Char.toNat) p.text[i]
  guarded : i < 2147483648 →
    ByteIndex.Corresponds p.text i (StringIndex.property p.text (Assign.indexKey i))

structure ByteIndex.Ordinary (p : Setup) (i : Nat) (d : Datum) : Prop where
  beyond : p.text.length ≤ i
  field : p.write = some ((Nat.toDigits 10 i).map Char.toNat,d)
  descriptor : ∃ o, p.after.node freshId = some o ∧
    o.own (Assign.indexKey i) = some (Descriptor.fresh (.primitive d))
  absent : StringIndex.property p.text (Assign.indexKey i) = none

def ByteIndex.ReadAt (p : Setup) (name : Text) (d : Datum) : Prop :=
  ∀ call : Calls JsProof.Test262.BoxedBrand.State,
    Get call p.after freshId (.string name) (receiver p.text p.construct) 3
      (.normal (.primitive d),p.after)

theorem ByteIndex.indexed (made : Created p.text) (small : i < Arrays.maxLength)
    (apart : ByteIndex.Unwritten p i) (canonical : Key.string name = Assign.indexKey i)
    (seen : ByteIndex.ReadAt p name d) : ByteIndex.Indexed p i d := by
  have expected := ByteIndex.result made small apart canonical seen
  obtain ⟨o,h,_,desc⟩ := ByteIndex.current made small apart
  refine ⟨apart,expected,?_,⟨o,h,desc⟩,?_,fun ok => ByteIndex.replay made.valid ok rfl⟩
  · rw [expected]
    exact ByteIndex.read made small apart
  · exact fun hit => probe made (indexUnit _ small hit)

theorem ByteIndex.ordinary {k : Text} {v : Datum} (made : Created p.text)
    (set : p.Stored) (small : i < Arrays.maxLength) (canonical : Key.string name = Assign.indexKey i)
    (seen : ByteIndex.ReadAt p name d) (wrote : p.write = some (k,v))
    (same : Assign.indexKey i = .string k) : ByteIndex.Ordinary p i d := by
  have beyond : p.text.length ≤ i := Nat.le_of_not_lt fun hit =>
    ByteIndex.untouched made set hit k v wrote same
  rw [Setup.Stored,wrote] at set
  obtain ⟨o,h,desc⟩ := set.2.2.2
  let call : Calls JsProof.Test262.BoxedBrand.State := fun _ _ _ h => (.typeError,h)
  have get := seen call
  rw [canonical,same] at get
  have here : Get call p.after freshId (.string k) (receiver p.text p.construct) 1
      (.normal (.primitive v),p.after) := ⟨_,.own h desc,.data⟩
  have eq := Get.deterministic get here
  have value := Objects.Value.primitive.inj (Objects.Completion.normal.inj (congrArg Prod.fst eq))
  subst d
  have key : (Nat.toDigits 10 i).map Char.toNat = k := Key.string.inj same
  exact ⟨beyond,by rw [key,wrote],⟨o,h,by rw [same]; exact desc⟩,indexAbsent _ small beyond⟩

theorem ByteIndex.classify (made : Created p.text) (set : p.Stored)
    (small : i < Arrays.maxLength) (canonical : Key.string name = Assign.indexKey i)
    (seen : ByteIndex.ReadAt p name d) :
    ByteIndex.Indexed p i d ∨ ByteIndex.Ordinary p i d := by
  cases wrote : p.write with
  | none =>
    refine .inl (ByteIndex.indexed made small ?_ canonical seen)
    intro key value yes
    rw [wrote] at yes
    contradiction
  | some pair =>
    obtain ⟨k,v⟩ := pair
    by_cases same : Assign.indexKey i = .string k
    · exact .inr (ByteIndex.ordinary made set small canonical seen wrote same)
    refine .inl (ByteIndex.indexed made small ?_ canonical seen)
    intro key value yes
    rw [wrote] at yes
    cases yes
    exact same

theorem ByteIndex.indices_exclusive (index : ByteIndex.Indexed p i d)
    (field : ByteIndex.Ordinary p i d) : False :=
  index.separate _ _ field.field rfl

theorem ByteIndex.in_range (made : Created p.text) (set : p.Stored)
    (hit : i < p.text.length) (canonical : Key.string name = Assign.indexKey i)
    (seen : ByteIndex.ReadAt p name d) :
    d = .text [p.text[i]] ∧ ByteIndex.Indexed p i d := by
  have index := ByteIndex.indexed made (Nat.lt_of_lt_of_le hit made.size)
    (ByteIndex.untouched made set hit) canonical seen
  exact ⟨index.expected.trans (dite_eq_left hit),index⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.indexed
#print axioms JsProof.JSCert.Source.ByteIndex.ordinary
#print axioms JsProof.JSCert.Source.ByteIndex.classify
#print axioms JsProof.JSCert.Source.ByteIndex.indices_exclusive
#print axioms JsProof.JSCert.Source.ByteIndex.in_range
