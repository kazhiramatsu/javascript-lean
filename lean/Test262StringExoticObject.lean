import ObjectStringEntries
import ObjectStringConversion
import Test262BoxedReceiver
import Test262PropertyHelper

/-! Model the wrapper stored by new String and the temporary wrapper
used in GetV. Its StringData, prototype, length and individual code
units all derive from the same input. Accessors keep the actual
receiver even when the holder is a temporary wrapper. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringExotic
open Values Objects
open BoxedBrand (Receiver Family State World initial freshId boxing)
open StringIndex (data)

def heap (s : Text) := (Receiver.string s).heap .posZero
def receiver (s : Text) (construct : Bool) : Objects.Value :=
  if construct then .object freshId else .primitive (.text s)

structure Created (s : Text) : Prop where
  constructorName : BoxedBrand.Reads initial 1 "String" Family.string.ctor
  proto : BoxedBrand.Reads initial Family.string.ctor "prototype" Family.string.proto
  size : s.length ≤ Arrays.maxLength
  valid : Text.Valid s
  allocation : initial.node freshId = none ∧
    (heap s).nodes = (initial.allocate (Receiver.string s).node).2.nodes
  stored : BoxedBrand.slot (heap s).extra.slots freshId = some (.text s)
  lookup : (heap s).node freshId = some (Receiver.string s).node
  exotic : ∀ k, (Receiver.string s).node.own k =
    StringIndex.own s (StringIndex.base (some Family.string.proto) s) k
  temporary : Assign.Executes boxing.ops initial (Assign.toObject (.primitive (.text s)))
    ⟨.normal freshId,heap s,[.box (.primitive (.text s)) (.normal freshId)]⟩

theorem created {s : Text} (ok : (Receiver.string s).valid = true) : Created s := by
  change decide (s.length ≤ 4294967295 ∧ s.all (fun u => u < 65536)) = true at ok
  obtain ⟨size,safe⟩ := of_decide_eq_true ok
  refine ⟨BoxedBrand.binding .string,BoxedBrand.prototype .string,size,?_,
    BoxedBrand.fresh _ _,BoxedBrand.payload (.string s) _,BoxedBrand.cell _ _,?_,?_⟩
  · have len : s.length ≤ 9007199254740991 := Nat.le_trans size (by decide)
    exact (Strings.allowed_iff.mp ((Bool.and_eq_true ..).mpr ⟨safe,decide_eq_true len⟩)).1
  · exact StringIndex.agrees size (StringIndex.base_separate size _)
  · have exec := BoxedBrand.boxed (r := .string s) ok rfl .posZero
    exact Assign.run_iff.mp (Boxing.run_iff.mpr exec)

def trial := Objects.Value.primitive (.text (Assignments.ascii "unlikelyValue"))

structure Probed (s : Text) (name : Text) (u : Nat) : Prop where
  inRange : ∃ i, ∃ h : i < s.length, Key.string name = Assign.indexKey i ∧ s[i] = u
  found : (Receiver.string s).node.own (.string name) = some (data u)
  readable : ∀ call : Calls State, ∀ v,
    Get call (heap s) freshId (.string name) v 1 (.normal (.primitive (.text [u])),heap s)
  enumerable : Properties.Enumerates (heap s) freshId (.string name)
  readonly : ∀ call : Calls State, Properties.WriteProbe call (heap s) freshId (.string name)
    (.primitive (.text [u])) trial false (heap s)
  locked : Properties.delete (heap s) freshId (.string name) = some (.normal false,heap s)

theorem probe {s name u} (made : Created s)
    (own : StringIndex.property s (.string name) = some (data u)) : Probed s name u := by
  obtain ⟨i,h,eq,value⟩ := (StringIndex.property_iff made.size).mp own
  have same : u = s[i] := by
    unfold data at value
    cases value
    rfl
  have hit : (Receiver.string s).node.own (.string name) = some (data u) := by
    rw [made.exotic,StringIndex.own,eq,StringIndex.base_separate made.size _ i h]
    rw [eq] at own
    exact own
  have no : Properties.same (.primitive (.text [u])) trial = false := by
    apply Bool.eq_false_iff.mpr
    intro test
    have eqv := (Properties.same_iff _ _).mp test
    cases eqv
  refine ⟨⟨i,h,eq,same.symm⟩,hit,fun _ _ => ⟨_,.own made.lookup hit,.data⟩,
    .own made.lookup hit rfl,?_,?_⟩
  · exact fun _ => ⟨heap s,_,⟨_,.own made.lookup hit,.readonly⟩,
      ⟨_,.own made.lookup hit,.data⟩,no,.inr ⟨rfl,rfl⟩⟩
  · simp only [Properties.delete,made.lookup,hit]
    rfl

end JsProof.Test262.StringExotic
