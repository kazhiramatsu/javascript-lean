import Test262SpeciesEdit
import Test262SpeciesPropertyCtor
import Test262ArgumentsMethods
import Test262ArgumentsLinks

/-! The species function has no formal parameters. Its only observable
arguments properties are length and index zero. Both properties agree
with the full arguments setup in either Script mode. The single supplied
argument is the non-negative count produced by ArraySpeciesCreate. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesCaptures
open Objects

abbrev Realm := SpeciesScripts.Realm
abbrev State := SpeciesScripts.State
abbrev V := Objects.Value
abbrev Scalar := SpeciesScripts.Scalar

def slots (n : Nat) : Object :=
  Arguments.visible ArrayScripts.objectProto [SpeciesScripts.index n]

def Captures (o : Object) (n : Nat) : Prop :=
  o.own Assign.lengthKey = some (Arguments.size 1) ∧
  o.own (Assign.indexKey 0) = some (.fresh (SpeciesScripts.index n))

theorem projected (n : Nat) : Captures (slots n) n := by
  refine ⟨Arguments.initial_length _ _,?_⟩
  exact Arguments.initial_index _ [SpeciesScripts.index n] 0 (by change 1 ≤ Arrays.maxLength;decide) (by decide)

theorem both_modes (n : Nat) (strict : Bool) (f iter : ObjectId) :
    Captures (ArgumentScripts.withMethods strict (slots n) f iter) n ∧
    (if strict then [] else ArgumentScripts.aliases 0 [] [SpeciesScripts.index n]) = [] := by
  refine ⟨?_,?_⟩
  · unfold Captures
    rw [ArgumentScripts.own_other (by decide) (by decide),
      ArgumentScripts.own_other (by decide) (by decide)]
    exact projected n
  · rw [ArgumentScripts.no_formals]
    cases strict <;> rfl

theorem allocated (h : Realm) (n : Nat) :
    h.node (h.allocate (slots n)).1 = none ∧
    (h.allocate (slots n)).2.node (h.allocate (slots n)).1 = some (slots n) ∧
    ∀ i o, h.node i = some o → (h.allocate (slots n)).2.node i = some o :=
  ⟨h.allocate_fresh _,h.node_allocate _,fun _ _ before => Heap.allocate_preserves before _⟩

def minusZero : V := .primitive (.number .negZero)

theorem negative_zero (h : Realm) :
    (ArrayScripts.Constant.whole true 0).value = .number .negZero ∧
    SpeciesEdits.convert h minusZero = some (.normal (.natural 0),h) ∧
    SpeciesScripts.index 0 = .primitive (.number .posZero) ∧
    ArrayScripts.same false (SpeciesScripts.index 0) minusZero = false :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem zero_size (m : ArrayEdit.Method) (source : V) (len first : Nat) :
    let request : ArrayEdit.Request := ⟨m,source,[SpeciesScripts.index first,minusZero]⟩
    request.count len first (ArraySearch.truncate .negZero) = 0 := by
  rw [ArraySearch.trunc_special.2.2.1]
  cases m with
  | slice =>
    change min len 0 - first = 0
    rw [Nat.min_zero,Nat.zero_sub]
  | splice =>
    change min (len-first) 0 = 0
    exact Nat.min_zero _

theorem not_negative_zero (n : Nat) : SpeciesScripts.index n ≠ minusZero := by
  unfold SpeciesScripts.index ArrayCallback.indexValue minusZero
  unfold Values.Number.ofNat Values.Number.fromMagnitude Values.Number.negZero
  split <;> intro bad <;> cases bad

theorem count_injective {a b : Nat} (small : a ≤ ArraySearch.limit) (bound : b ≤ ArraySearch.limit)
    (equal : SpeciesScripts.index a = SpeciesScripts.index b) : a = b := by
  have within : ArraySearch.limit ≤ 2^53 := by decide
  have numbers : Values.Number.ofNat a = Values.Number.ofNat b := by
    injection equal with same
    injection same
  exact Values.Number.natural_injective (Nat.le_trans small within) (Nat.le_trans bound within) numbers

end JsProof.Test262.SpeciesCaptures
