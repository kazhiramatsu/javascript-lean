import Test262RestArguments

/-!
Use the existing length and indexed Get relations on the tagged array. All expected values in this grammar are unsigned integers of at most 32 bits, so equality implies SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RestCapture
open JsProof.Objects
open GeneratorMeta (V key num unpack repack)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take textToken numberToken tight)
open ArrayScripts (Realm arrayProto arrayCtor)
open Objects.Assign (lengthKey indexKey)
open Objects.FunctionDispatch (Request)
open RestArguments (deny root global initial packed object cell Captured capture numbers number message same)
open Arguments.Apply (Items Listed)

variable {h t : Realm} {i k : ObjectId} {xs ys : List V}

/-- A successful dense read means Get at every index, in ascending
order, with the passed array as receiver. -/
theorem suffix (node : h.node i = some (object xs)) (small : xs.length ≤ Arrays.maxLength)
    (room : k + ys.length ≤ xs.length) (eq : ∀ j, cell xs (k+j) = cell ys j) :
    Items deny h i k ys.length ys := by
  induction ys generalizing k with
  | nil => exact .done
  | cons y rest ih =>
    have idx := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      (Nat.le_trans room small)
    have ok : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map];exact small
    have own := Arrays.build_slot (some arrayProto) xs.length ok idx
    have first : cell xs k = some y := eq 0
    rw [RestArguments.dense,first] at own
    apply Items.next ⟨_,.own node own,.data⟩
    apply ih
    · rw [Nat.succ_add]; exact room
    intro j
    rw [Nat.succ_add]; exact eq (j+1)

theorem listed (node : h.node i = some (object xs)) (small : xs.length ≤ Arrays.maxLength) :
    Listed deny h i xs := by
  have own : (object xs).own lengthKey = some (Arrays.lengthDesc xs.length true) := rfl
  refine ⟨.ofNat xs.length,⟨_,.own node own,.data⟩,?_⟩
  rw [ArraySearch.length_nat (Nat.le_trans small (by decide))]
  apply suffix node small
  · rw [Nat.zero_add];exact Nat.le_refl _
  intro j;rw [Nat.zero_add]

def Compared (s : Realm) (id : ObjectId) (actual expected : List V) :=
  let fresh := s.nodes.length
  let u := packed s expected
  id ≠ fresh ∧
  RestArguments.Packed s expected fresh u ∧ u.node id = some (object actual) ∧
  Listed deny u id actual ∧ Listed deny u fresh expected ∧ actual = expected ∧
  actual.length = expected.length ∧ (∀ j, cell actual j = cell expected j)

theorem compared (node : h.node i = some (object xs))
    (small : xs.length ≤ Arrays.maxLength) (eq : xs = ys) : Compared h i xs ys := by
  subst ys
  have fresh := RestArguments.allocate h small
  have old := fresh.2.2.2.2.2.2 i _ node
  exact ⟨Nat.ne_of_lt (Heap.node_lt node), fresh, old,
    listed old small, listed fresh.2.1 small, rfl, rfl, fun _ => rfl⟩

/-- The two arrays can be compared again at any later heap which still
contains their respective nodes. -/
theorem repeatable (a : h.node i = some (object xs)) (b : h.node k = some (object ys))
    (small : xs.length ≤ Arrays.maxLength) (eq : xs = ys) :
    Listed deny h i ys ∧ Listed deny h k xs := by
  subst ys;exact ⟨listed a small,listed b small⟩

end JsProof.Test262.RestCapture
