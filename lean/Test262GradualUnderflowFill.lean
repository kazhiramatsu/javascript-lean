import Test262GradualUnderflowSeries
import ObjectArrayCreate
import ObjectRules

/-!
Filling an Array(n) with a varying sequence of values. The induction maintains every initialized slot, the remaining holes and the length. The array prototype and Object.prototype have no inherited indexed entries. Each successful set agrees with the array-exotic indexed definition and the ordinary property search.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GradualUnderflow
open Values (Text Number)
open Values.Binary64 (infinity unit units)
open Decimal (scale scale_pos)
open GeneratorMeta (V key num unpack repack)
open AnnexProperty (allowed permit)
open Objects (ObjectId Object Descriptor Heap Calls)
open Objects.Assign (indexKey lengthKey)
open Objects.Arrays

abbrev Store := Heap Unit

def boxed (x : Number) : V := .primitive (.number x)

def base : Store := ⟨[{},build (some 0) 0 []],()⟩

def partialArray (n : Nat) (f : Nat → Number) : Nat → Object
  | 0 => build (some 1) n []
  | i+1 => (partialArray n f i).put (indexKey i) (.fresh (boxed (f i)))

def heap (n : Nat) (f : Nat → Number) (i : Nat) :=
  (base.allocate (partialArray n f i)).2

theorem created (f : Nat → Number) (bound : n ≤ maxLength) :
    Constructs (some 1) [num n] (some (partialArray n f 0)) ∧ base.node 2 = none ∧
      base.allocate (partialArray n f 0) = (2,heap n f 0) :=
  ⟨.length (asLength_natural bound),rfl,rfl⟩

structure Filled (n : Nat) (f : Nat → Number) (i : Nat) : Prop where
  count : i ≤ n
  size : lengthOf (partialArray n f i) = some (n,true)
  parent : (partialArray n f i).prototype = some 1
  openArray : (partialArray n f i).extensible = true
  stored : ∀ j, j < i → (partialArray n f i).own (indexKey j) = some (.fresh (boxed (f j)))
  holes : ∀ j, i ≤ j → j < maxLength → (partialArray n f i).own (indexKey j) = none

variable {n i j : Nat} {f : Nat → Number}

theorem empty (f : Nat → Number) (small : n ≤ maxLength) : Filled n f 0 :=
  ⟨Nat.zero_le _, build_length _ _ small,rfl,rfl,(fun _ h => nomatch h),
    fun _ _ ok => build_slot _ n (xs:=[]) (Nat.zero_le _) ok⟩

theorem Filled.more (a : Filled n f i) (inside : i < n) : Filled n f (i+1) := by
  have small := Nat.lt_of_lt_of_le inside (length_bound a.size)
  refine ⟨inside,?_,a.parent,a.openArray,?_,?_⟩
  · rw [partialArray,lengthOf,Object.own_put_other _ (Ne.symm (indexKey_not_length small))]
    exact a.size
  · intro j below
    rw [partialArray]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ below) with rfl|lt
    · exact Object.own_put ..
    · have diff : indexKey j ≠ indexKey i :=
        fun eq => Nat.ne_of_lt lt (indexKey_injective (Nat.lt_trans lt small) small eq)
      rw [Object.own_put_other _ diff]
      exact a.stored j lt
  · intro j after limit
    have diff : indexKey j ≠ indexKey i :=
      fun eq => Nat.ne_of_lt after (indexKey_injective small limit eq.symm)
    rw [partialArray,Object.own_put_other _ diff]
    exact a.holes j (Nat.le_of_lt after) limit

theorem filled (f : Nat → Number) (small : n ≤ maxLength) (inside : i ≤ n) : Filled n f i := by
  induction i with
  | zero => exact empty f small
  | succ i ih => exact (ih (Nat.le_of_succ_le inside)).more inside

def Reads (h : Store) (j : Nat) (x : Number) :=
  (indexKey j).arrayIndex = some j ∧
  ∀ call, Objects.Get call h 2 (indexKey j) (.object 2) 1 (.normal (boxed x),h)

theorem Filled.read (a : Filled n f i) (earlier : j < i) : Reads (heap n f i) j (f j) := by
  have small := Nat.lt_of_lt_of_le earlier (Nat.le_trans a.count (length_bound a.size))
  exact ⟨indexKey_parses small,fun _ =>
    ⟨_,.own (base.node_allocate _) (a.stored j earlier),.data⟩⟩

def Writes (h : Store) (n i : Nat) (x : Number) (t : Store) :=
  ∃ o next, h.node 2 = some o ∧ lengthOf o = some (n,true) ∧
    (indexKey i).arrayIndex = some i ∧ Objects.Search h 2 (indexKey i) 3 none ∧
    writeElement o n true (indexKey i) (boxed x) = (true,next) ∧
    h.setNode 2 next = t ∧
    ∀ call, Objects.Set call h 2 (indexKey i) (boxed x) (.object 2) 3 (.normal true,t)

theorem Filled.write (a : Filled n f i) (inside : i < n) :
    Writes (heap n f i) n i (f i) (heap n f (i+1)) := by
  have small := Nat.lt_of_lt_of_le inside (length_bound a.size)
  have absent := a.holes i (Nat.le_refl _) small
  have parent : (heap n f i).node 1 = some (build (some 0) 0 []) := rfl
  have root : (heap n f i).node 0 = some {} := rfl
  have here : (heap n f i).node 2 = some (partialArray n f i) := base.node_allocate _
  have search : Objects.Search (heap n f i) 2 (indexKey i) 3 none :=
    .parent here absent a.parent (.parent parent (build_slot _ _ (xs:=[]) (Nat.zero_le _) small)
      rfl (.missing root rfl rfl))
  refine ⟨_,partialArray n f (i+1),here,a.size,indexKey_parses small,search,?_,rfl,?_⟩
  · have below : eligible n (indexKey i) = false := by
      rw [eligible,indexKey_parses small]
      exact decide_eq_false (Nat.not_le.mpr inside)
    apply write_existing true below
    rw [Object.replacement,absent,a.openArray]
    rfl
  · exact fun _ => ⟨_,search,.absent (.create here absent a.openArray)⟩

end JsProof.Test262.GradualUnderflow
