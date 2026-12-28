import ObjectArrayDescriptor
import ObjectRules
import ObjectRegExpNamedArray

/-! Own data properties of fresh match arrays shadow prototype
accessors. Contrast direct creation with ordinary Get and Set on a
hole. A hostile inherited accessor would receive the array itself. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpShield
open Assign (indexKey lengthKey)
open RegExpCore (Hit array)
variable {S : Type} {h : Heap S} {o parent t : Object} {a : Hit}

def access (g s : ObjectId) : Properties.Fields :=
  {getter := some (some g),setter := some (some s)}

def descriptor (g s : ObjectId) := Descriptor.accessor (some g) (some s) false false

theorem array_slot (openObject : o.extensible = true) (free : o.own (indexKey i) = none)
    (size : Arrays.lengthOf o = some (i,true)) (small : i < Arrays.maxLength)
    (made : Arrays.element o i true (indexKey i) (access g s) = some t) :
    t.own (indexKey i) = some (descriptor g s) ∧ Arrays.lengthOf t = some (i+1,true) ∧
    ∀ k, k ≠ indexKey i → k ≠ lengthKey → t.own k = o.own k := by
  have allowed : Properties.validate o.extensible (o.own (indexKey i)) (access g s) =
      some (descriptor g s) := by rw [openObject,free];rfl
  rw [Arrays.element,allowed] at made
  have placed : Arrays.defineSlot o i true (indexKey i) (descriptor g s) = some t := made
  have length := Arrays.defined_length placed (Arrays.indexKey_parses small) size
  rw [Nat.max_eq_right (Nat.le_succ _)] at length
  exact ⟨Arrays.defined_slot placed,length,fun _ k l => Arrays.defined_frame placed k l⟩

theorem data_only (node : h.node i = some o) (data : o.own k = some (.fresh v))
    (call : Calls S) (fuel : Nat) :
    Get call h i k (.object i) (fuel+1) (.normal v,h) :=
  ⟨_,.own node data,.data⟩

theorem get_hole (node : h.node i = some o) (empty : o.own k = none)
    (prototype : o.prototype = some j) (base : h.node j = some parent)
    (armed : parent.own k = some (descriptor g s)) (call : Calls S) :
    Get call h i k (.object i) 2 (call g (.object i) [] h) :=
  ⟨_,.parent node empty prototype (.own base armed),.getter⟩

theorem set_hole (node : h.node i = some o) (empty : o.own k = none)
    (prototype : o.prototype = some j) (base : h.node j = some parent)
    (armed : parent.own k = some (descriptor g s)) (call : Calls S) (v : Value) :
    Set call h i k v (.object i) 2 ((call s (.object i) [v] h).map fun _ => true) :=
  ⟨_,.parent node empty prototype (.own base armed),.setter⟩

theorem numbered (node : h.node i = some (array proto text n a)) (small : n < Arrays.maxLength)
    (bound : j ≤ n) (v : Arrays.slot (a.values n) j = some item) (call : Calls S) :
    Get call h i (indexKey j) (.object i) 3 (.normal item,h) :=
  data_only node (by rw [RegExpCore.element small bound,v];rfl) call 2

def Shielded (h : Heap S) (i : ObjectId) (n : Nat) (a : Hit) :=
  ∀ call : Calls S, Get call h i RegExpExec.zeroKey (.object i) 3 (.normal a.full,h) ∧
    ∀ j, j < n → Get call h i (indexKey (j+1)) (.object i) 3
      (.normal (a.stop.value (j+1)),h)

theorem anonymous (node : h.node i = some o) (made : RegExpCore.Entries o s n a) :
    Shielded h i n a := fun call =>
  ⟨data_only node made.full call 2,fun j bound => data_only node (made.numbered j bound) call 2⟩

theorem named (node : h.node i = some o) (made : RegExpNames.Attached o s n a k) :
    Shielded h i n a := fun call =>
  ⟨data_only node made.full call 2,fun j bound => data_only node (made.numbered j bound) call 2⟩

end JsProof.Objects.RegExpShield
