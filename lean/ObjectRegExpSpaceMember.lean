import ObjectRegExpSpaceTable
import ObjectArraySearch
import ObjectArrayCreate
import NumberOrder

/-! Dense numeric Array projection for Array.prototype.indexOf.
All probes go through HasProperty and Get. Neither can reach an
accessor at an inherited index because every in-range slot is own. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.RegExpSpaceTable
open ArraySearch (limit Request Query prepare probe window)
open Values (Number)

def number (n : Nat) := Value.primitive (.number (.ofNat n))
def cells (xs : List Nat) : Arrays.Slots := xs.map fun n => some (number n)
def table (xs : List Nat) := Arrays.build (some 1) xs.length (cells xs)
def methodKey : Key := .string [105,110,100,101,120,79,102]
def prototype := (Arrays.build (some 0) 0 []).put methodKey (.data (.object 2) true false true)
def heap (xs : List Nat) : Heap Unit := ⟨[{},prototype,{},table xs],()⟩
def call : Calls Unit := fun _ _ _ h => (.typeError,h)

def convert (h : Heap Unit) : Value → Option (Outcome Unit ArraySearch.Offset)
  | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
  | _ => none

def library := ArraySearch.ordinary call (fun _ _ => none) convert
def request (u : Nat) : Request := ⟨.indexOf,.object 3,number u,none⟩
def search (n u : Nat) : Query Unit :=
  ⟨library,.indexOf,3,number u,window .indexOf n none⟩

def valid (xs : List Nat) :=
  decide (xs.length ≤ Arrays.maxLength) && decide ((table xs).own methodKey = none) &&
    xs.all (fun u => decide (u < 65536))

structure Dense (xs : List Nat) : Prop where
  size : xs.length ≤ Arrays.maxLength
  slot : Arrays.literal (some 1) (cells xs) = some (table xs)
  lookup : Get call (heap xs) 3 methodKey (.object 3) 4 (.normal (.object 2),heap xs)
  units : xs.all (fun u => decide (u < 65536)) = true

theorem dense (ok : valid xs = true) : Dense xs := by
  obtain ⟨ok,units⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,absent⟩ := Bool.and_eq_true_iff.mp ok
  have small := of_decide_eq_true size
  have len : (cells xs).length = xs.length := List.length_map _
  refine ⟨small,?_,?_,units⟩
  · rw [Arrays.literal,len,ite_eq_left small];rfl
  · exact ⟨_,.parent (o := table xs) rfl (of_decide_eq_true absent) rfl
      (.own (o := prototype) rfl (Object.own_put ..)),.data⟩

theorem prepared (ok : Dense xs) (u : Nat) :
    prepare library (heap xs) (request u) = some (.normal (search xs.length u),heap xs) := by
  have read : library.get (heap xs) 3 Assign.lengthKey =
      some (.normal (number xs.length),heap xs) := rfl
  have size : xs.length ≤ limit := Nat.le_trans ok.size (show Arrays.maxLength ≤ limit by decide)
  have cast : library.convert (heap xs) (number xs.length) =
      some (.normal (.natural xs.length),heap xs) := by
    change some (Completion.normal (ArraySearch.truncate (.ofNat xs.length)),heap xs) = _
    rw [ArraySearch.trunc_nat (Nat.le_trans size (show limit ≤ 2^53 by decide))]
  rw [prepare]
  have boxed : ArraySearch.toObject library (heap xs) (request u).receiver = some (.normal 3,heap xs) := rfl
  rw [boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [read]
  dsimp only [Option.bind,Outcome.bind]
  rw [cast]
  change ArraySearch.afterLength library (request u) 3 (ArraySearch.toLength (.natural xs.length))
    (heap xs) = _
  have eq : ArraySearch.toLength (.natural xs.length) = xs.length := Nat.min_eq_left size
  rw [eq]
  generalize xs.length = n
  cases n <;> rfl

theorem found (ok : Dense xs) (low : i < xs.length)
    (cell : Arrays.slot (cells xs) i = some (number v)) :
    probe library .indexOf (heap xs) 3 i =
      some (.normal (some (number v)),heap xs) := by
  have own := Arrays.literal_slot ok.slot i (Nat.lt_of_lt_of_le low ok.size)
  rw [cell] at own
  have located : Search (heap xs) 3 (Assign.indexKey i) 4 (some ⟨3,.fresh (number v)⟩) :=
    .own (o := table xs) rfl own
  have has : library.has (heap xs) 3 (Assign.indexKey i) = some (.normal true,heap xs) :=
    congrArg (Option.map fun hit => (Completion.normal (Option.isSome hit),heap xs))
      (search_iff.mp located)
  have read : library.get (heap xs) 3 (Assign.indexKey i) =
      some (.normal (number v),heap xs) :=
    get_iff.mp ⟨_,located,.data⟩
  delta probe
  dsimp only
  rw [has]
  change ArraySearch.read library (heap xs) 3 (Assign.indexKey i) = _
  rw [ArraySearch.read,read];rfl

theorem strict (a : v < 65536) (b : u < 65536) :
    (Number.ofNat v).strictEqual (.ofNat u) = true ↔ v = u := by
  have eq := Number.strict_int_iff (a := Int.ofNat v) (b := Int.ofNat u)
    (Nat.le_trans (Nat.le_of_lt a) (by decide)) (Nat.le_trans (Nat.le_of_lt b) (by decide))
  exact ⟨fun hit => Int.ofNat.inj (eq.mp hit),fun hit => eq.mpr (congrArg Int.ofNat hit)⟩

end JsProof.Objects.RegExpSpaceTable
