import FlowArrayValid
import FlowMap

/-! Every representable finite list of optional JavaScript values can
be presented as a real array in a fresh module. All property and prototype
facts for the pointwise map rule follow from this concrete construction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.InputArray
open Objects (Object Descriptor Search)
open Objects.Assign (lengthKey indexKey)
open Objects.Arrays (maxLength build cells lengthDesc slot)
open Mapping (proto)

variable {m : Module} {h : Heap} {xs : List (Option Val)} {k : Key}

def array (m : Module) (xs : List (Option Val)) := build (proto m) xs.length xs
def base (m : Module) := (Module.initial m).heap
def address (m : Module) := (base m).nodes.length
def heap (m : Module) (xs : List (Option Val)) := ArrayStore.append (base m) (array m xs)

theorem fits (small : xs.length ≤ maxLength) :
    Objects.Arrays.Fits (array m xs) xs.length := by
  intro name i d own idx
  have mem := ((array m xs).mem_creationOrder name).mpr (by rw [own]; rfl)
  have size : 0 + xs.length ≤ maxLength := by rw [Nat.zero_add]; exact small
  cases mem with
  | head => cases idx
  | tail _ rest =>
    obtain ⟨j,_,lt,parsed⟩ := indices size rest
    cases Option.some.inj (parsed.symm.trans idx)
    rw [Nat.zero_add] at lt
    exact lt

theorem distinct_keys (m : Module) (small : xs.length ≤ maxLength) :
    (array m xs).Unique := by
  have size : 0 + xs.length ≤ maxLength := by rw [Nat.zero_add]; exact small
  apply List.Pairwise.cons _ (distinct size)
  intro key mem eq
  obtain ⟨_,_,_,hit⟩ := indices size mem
  change lengthKey = key at eq
  cases eq
  cases hit

theorem record (ext : Extension m h) (small : xs.length ≤ maxLength) (ok : Allowed h xs) :
    RecordOK m h (array m xs) := by
  obtain ⟨_,plain,o,_,_,node,_⟩ := ext.tagged _ ext.prototypeArray
  refine ⟨⟨o,node⟩,?_,distinct_keys m small,?_⟩
  · intro i eq; cases eq; exact plain
  · intro name d mem
    cases mem with
    | head =>
      exact ⟨(Values.Datum.wellFormed_iff (.text [108,101,110,103,116,104])).mp rfl,trivial⟩
    | tail _ rest =>
      have size : 0 + xs.length ≤ maxLength := by rw [Nat.zero_add]; exact small
      obtain ⟨_,x,_,lt,rfl,rfl,seen⟩ := member size rest
      exact ⟨index_valid (Objects.Arrays.indexKey_parses (Nat.lt_of_lt_of_le lt size)),ok x seen⟩

theorem valid (small : xs.length ≤ maxLength) (ok : Allowed (base m) xs) :
    Extension m (heap m xs) :=
  (Extension.initial m).tag (record (Extension.initial m) small ok) rfl small (fits small)

theorem allocated (m : Module) (xs : List (Option Val)) :
    (heap m xs).node (address m) = some (array m xs) :=
  (base m).node_allocate _

theorem inherited (m : Module) (small : xs.length ≤ maxLength)
    (notIndex : k.arrayIndex = none) (diff : k ≠ lengthKey) :
    (array m xs).own k = none := by
  cases hit : (array m xs).own k with
  | none => rfl
  | some d =>
    have mem := ((array m xs).mem_creationOrder k).mpr (by rw [hit]; rfl)
    cases mem with
    | head => exact False.elim (diff rfl)
    | tail _ rest =>
      have size : 0 + xs.length ≤ maxLength := by rw [Nat.zero_add]; exact small
      obtain ⟨_,_,_,index⟩ := indices size rest
      cases notIndex.symm.trans index

theorem empty_proto (m : Module) {i : Nat} (lt : i < maxLength) :
    (Module.arrayObject m).own (indexKey i) = none := by
  cases own : (Module.arrayObject m).own (indexKey i) with
  | none => rfl
  | some d =>
    exact False.elim (Nat.not_lt_zero i (Module.prototype_fits m _ _ _ own
      (Objects.Arrays.indexKey_parses lt)))

theorem positions (m : Module) (xs : List (Option Val)) :
    address m = Module.arrayProto m + 1 ∧
    (heap m xs).nodes.length = Module.arrayProto m + 2 :=
  ⟨Module.initial_length m, by
    have len : (heap m xs).nodes.length = address m + 1 := List.length_append
    rw [len,address,base,Module.initial_length]⟩

theorem source (m : Module) (small : xs.length ≤ maxLength) :
    Mapping.Source m (heap m xs) (address m) xs.length (slot xs) := by
  have root : (heap m xs).node 0 = some {} := rfl
  have parent : (heap m xs).node (Module.arrayProto m) = some (Module.arrayObject m) :=
    Objects.Heap.allocate_preserves (Module.initial_array m) _
  have input := allocated m xs
  obtain ⟨addr,len⟩ := positions m xs
  refine ⟨(Extension.initial m).freshObject (array m xs),(fun _ => rfl),small,?_,?_,.inr ⟨?_,?_⟩,?_⟩
  · refine ⟨Module.arrayProto m,true,false,true,?_⟩
    rw [len]
    exact .parent input (inherited m small rfl (by decide)) rfl (.own parent rfl)
  · refine ⟨address m,true,false,false,?_⟩
    rw [len]
    exact .own input rfl
  · rw [len]
    exact .parent input (inherited m small rfl (by decide)) rfl
      (.parent parent rfl rfl (.missing root rfl rfl))
  · have ne : address m ≠ Module.arrayProto m := by rw [addr]; exact Nat.succ_ne_self _
    rw [len,Objects.Prototypes.walk,ite_eq_right ne,input]
    dsimp only [Option.bind,array,build,proto]
    rw [Objects.Prototypes.walk,ite_eq_left rfl]
  · intro k lt
    have below := Nat.lt_of_lt_of_le lt small
    have cell : (array m xs).own (indexKey k) = (slot xs k).map Descriptor.fresh :=
      Objects.Arrays.build_slot _ _ small below
    cases found : slot xs k with
    | none =>
      rw [found] at cell
      rw [Mapping.Slot,len]
      exact .parent input cell rfl
        (.parent parent (empty_proto m below) rfl (.missing root rfl rfl))
    | some v =>
      rw [found] at cell
      refine ⟨address m,true,true,true,?_⟩
      rw [len]
      exact .own input cell

end JsProof.Flow.InputArray
