import JSourceStringModel

/-! The Test262 lookup after the optional ordinary field write.
A miss must cross both actual prototypes before yielding undefined.
An own hit cannot have been overwritten by a successful setup. -/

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

open JsProof.Test262.BoxedBrand (parent familyNode home keeps initial)
open JsProof.Test262.PrimitiveHome (key)

variable {i : Nat} {s : Text} {p : Setup}

def ByteIndex.Unwritten (p : Setup) (i : Nat) : Prop :=
  ∀ name d, p.write = some (name,d) → Assign.indexKey i ≠ Key.string name

def ByteIndex.element (s : Text) (i : Nat) : Datum :=
  if h : i < s.length then .text [s[i]] else .undef

theorem ByteIndex.base_index (made : Created s) (small : i < Arrays.maxLength) :
    (Receiver.string s).node.own (Assign.indexKey i) =
      StringIndex.property s (Assign.indexKey i) := by
  rw [made.exotic,StringIndex.own]
  have h : (StringIndex.base (some Family.string.proto) s).own (Assign.indexKey i) = none := by
    change (if Assign.indexKey i = Assign.lengthKey then some _ else none) = _
    exact ite_eq_right (Arrays.indexKey_not_length small)
  rw [h]

theorem ByteIndex.absent_parent (a : Option ObjectId) (b : ObjectId)
    (small : i < Arrays.maxLength) : (parent a b).own (Assign.indexKey i) = none := by
  have ne (name : String) (bad : (key name).arrayIndex = none) : Assign.indexKey i ≠ key name := by
    intro eq
    have seen := Arrays.indexKey_parses small
    rw [eq,bad] at seen
    contradiction
  change (if Assign.indexKey i = key "toString" then some _ else
    if Assign.indexKey i = key "valueOf" then some _ else none) = _
  rw [ite_eq_right (ne "toString" (by decide +kernel)),
      ite_eq_right (ne "valueOf" (by decide +kernel))]

theorem ByteIndex.untouched (made : Created p.text) (set : p.Stored) (hit : i < p.text.length) :
    ByteIndex.Unwritten p i := by
  intro name d wrote eq
  rw [Setup.Stored,wrote] at set
  let call : Calls JsProof.Test262.BoxedBrand.State := fun _ _ _ h => (.typeError,h)
  have success := set.2.2.1 call
  rw [← eq] at success
  have small := Nat.lt_of_lt_of_le hit made.size
  have own := (ByteIndex.base_index made small).trans (indexUnit p.text small hit)
  have blocked : Objects.Set call (heap p.text) freshId (Assign.indexKey i)
      (.primitive d) (.object freshId) 1 (.normal false,heap p.text) :=
    ⟨_,.own made.lookup own,.readonly⟩
  cases Objects.Set.deterministic success blocked

theorem ByteIndex.keep (p : Setup) {id : ObjectId} {o : Object} (ne : id ≠ freshId)
    (old : initial.node id = some o) : p.after.node id = some o := by
  have same : (heap p.text).node id = some o := keeps _ _ old
  rw [Setup.after]
  cases p.write with
  | none => exact same
  | some x =>
    obtain ⟨k,d⟩ := x
    exact (Heap.node_setNode_other _ ne _).trans same

theorem ByteIndex.current (made : Created p.text) (small : i < Arrays.maxLength)
    (apart : ByteIndex.Unwritten p i) :
    ∃ o, p.after.node freshId = some o ∧ o.prototype = some Family.string.proto ∧
      o.own (Assign.indexKey i) = StringIndex.property p.text (Assign.indexKey i) := by
  rw [Setup.after]
  cases written : p.write with
  | none => exact ⟨_,made.lookup,rfl,ByteIndex.base_index made small⟩
  | some x =>
    obtain ⟨k,d⟩ := x
    exact ⟨_,Heap.node_setNode made.lookup _,rfl,
      (Object.own_put_other _ (apart _ _ written) _).trans (ByteIndex.base_index made small)⟩

/-- Execute the same two cases as the pinned StringExotic.read.
For an absent element the inherited lookup reaches Object.prototype. -/
theorem ByteIndex.read (made : Created p.text) (small : i < Arrays.maxLength)
    (apart : ByteIndex.Unwritten p i) :
    JsProof.Test262.StringExotic.read p.after (Assign.indexKey i) =
      some (.primitive (ByteIndex.element p.text i)) := by
  obtain ⟨o,lookup,proto,det⟩ := ByteIndex.current made small apart
  rw [JsProof.Test262.StringExotic.read,ByteIndex.element]
  by_cases hit : i < p.text.length
  · rw [dite_eq_left hit]
    have own := det.trans (indexUnit _ small hit)
    have seen : Search p.after freshId (Assign.indexKey i) 3
        (some ⟨freshId,StringIndex.data p.text[i]⟩) := .own lookup own
    rw [search_iff.mp seen]
    rfl
  · rw [dite_eq_right hit]
    have miss := det.trans (indexAbsent _ small (Nat.le_of_not_lt hit))
    have none : Search p.after freshId (Assign.indexKey i) 3 none :=
      .parent lookup miss proto
        (.parent (ByteIndex.keep p (by decide) (home .string)) (ByteIndex.absent_parent _ _ small) rfl
          (.missing (ByteIndex.keep p (id := 0) (o := parent none 6) (by decide) rfl)
            (ByteIndex.absent_parent _ _ small) rfl))
    rw [search_iff.mp none]
    rfl

theorem ByteIndex.get (made : Created p.text) (small : i < Arrays.maxLength)
    (apart : ByteIndex.Unwritten p i) (call : Calls JsProof.Test262.BoxedBrand.State) (this : Objects.Value) :
    Get call p.after freshId (Assign.indexKey i) this 3
      (.normal (.primitive (ByteIndex.element p.text i)),p.after) :=
  reads (ByteIndex.read made small apart) call this

theorem ByteIndex.result {name : Text} {expected : Datum}
    (made : Created p.text) (small : i < Arrays.maxLength)
    (apart : ByteIndex.Unwritten p i) (canonical : Key.string name = Assign.indexKey i)
    (seen : ∀ call : Calls JsProof.Test262.BoxedBrand.State, Get call p.after freshId (.string name)
      (receiver p.text p.construct) 3 (.normal (.primitive expected),p.after)) :
    expected = ByteIndex.element p.text i := by
  let call : Calls JsProof.Test262.BoxedBrand.State := fun _ _ _ h => (.typeError,h)
  have got := seen call
  rw [canonical] at got
  have eq := Get.deterministic got (ByteIndex.get made small apart call _)
  exact Objects.Value.primitive.inj (Objects.Completion.normal.inj (congrArg Prod.fst eq))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.base_index
#print axioms JsProof.JSCert.Source.ByteIndex.absent_parent
#print axioms JsProof.JSCert.Source.ByteIndex.untouched
#print axioms JsProof.JSCert.Source.ByteIndex.keep
#print axioms JsProof.JSCert.Source.ByteIndex.current
#print axioms JsProof.JSCert.Source.ByteIndex.read
#print axioms JsProof.JSCert.Source.ByteIndex.get
#print axioms JsProof.JSCert.Source.ByteIndex.result
