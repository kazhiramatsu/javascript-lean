import Test262ArrayJoinNumbersJoin
import NumberOrder

/-!
Read the outer table length and both own properties of each row.
Fresh object identities start at 1. The loop guard compares binary64
values and its unit increment remains exactly representable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayJoinNumbers
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArrayJoin (item)
open ArrayJoin.Dense (array indexed)
set_option exponentiation.threshold 4096

def references (base : Nat) : List Row → List V
  | [] => []
  | _::rest => .object base :: references (base+1) rest

def pair (r : Row) := [raw r.value,Objects.Value.primitive (.text r.expected)]

def fetch (xs : List V) (owner : ObjectId) (k : Key) :=
  (ArrayJoin.Dense.base (array id xs) owner).get start owner k

def References (xs : List Row) (i : Nat) (r : Row) :=
  item xs i = some r ∧ fetch (references 1 xs) 0 (Assign.indexKey i) = some (.normal (.object (1+i)),start) ∧
  fetch (pair r) (1+i) (Assign.indexKey 0) = some (.normal (raw r.value),start) ∧
  fetch (pair r) (1+i) (Assign.indexKey 1) = some (.normal (.primitive (.text r.expected)),start)

def Guard (xs : List Row) (i : Nat) (ok : Bool) :=
  fetch (references 1 xs) 0 Assign.lengthKey =
    some (.normal (.primitive (.number (.ofNat xs.length))),start) ∧
  (Number.ofNat i).lt (.ofNat xs.length) = ok

structure Increment (i : Nat) : Prop where
  before : (Number.ofNat i).finiteUnits = some (false,i*2^1074)
  right : (Number.ofNat 1).finiteUnits = some (false,1*2^1074)
  after : (Number.ofNat (i+1)).finiteUnits = some (false,i*2^1074+1*2^1074)

variable {xs : List Row} {i : Nat} {r : Row}

theorem references_length (n : Nat) : (references n xs).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons x rest ih => rw [references,List.length_cons,List.length_cons,ih]

theorem reference (n : Nat) (hit : item xs i = some r) :
    item (references n xs) i = some (.object (n+i)) := by
  induction xs generalizing i n with
  | nil => cases hit
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      rw [references,item]
      rw [ih (n+1) (i:=k) hit,Nat.add_assoc,Nat.add_comm 1]

theorem reads (size : xs.length ≤ Arrays.maxLength) (hit : item xs i = some r) : References xs i r := by
  refine ⟨hit,indexed id (by rw [references_length];exact size) (reference 1 hit) 0 start,?_,?_⟩
  · exact indexed (xs:=pair r) (x:=raw r.value) (i:=0) id (show 2 ≤ Arrays.maxLength by decide)
      rfl (1+i) start
  · exact indexed (xs:=pair r) (x:=.primitive (.text r.expected)) (i:=1) id
      (show 2 ≤ Arrays.maxLength by decide) rfl (1+i) start

theorem gate (size : xs.length ≤ Arrays.maxLength) (index : i ≤ xs.length) :
    Guard xs i (decide (i < xs.length)) := by
  have safe : xs.length ≤ 2^53 := Nat.le_trans size (by decide)
  refine ⟨?_,Number.natural_lt (Nat.le_trans index safe) safe⟩
  have same : (array id (references 1 xs)).own Assign.lengthKey =
      some (Arrays.lengthDesc xs.length true) := by
    change some (Arrays.lengthDesc (references 1 xs).length true) = _
    rw [references_length]
  unfold fetch ArrayJoin.Dense.base
  dsimp only
  rw [ArrayJoin.Dense.fetch,same]
  rfl

theorem increments (size : xs.length ≤ Arrays.maxLength) (yes : i < xs.length) : Increment i := by
  have ok : i+1 ≤ 2^53 := Nat.le_trans yes (Nat.le_trans size (by decide))
  exact ⟨Number.natural_exact (Nat.le_of_succ_le ok),Number.natural_exact (by decide),
    by rw [Number.natural_exact ok,Nat.add_mul]⟩

end JsProof.Test262.ArrayJoinNumbers
