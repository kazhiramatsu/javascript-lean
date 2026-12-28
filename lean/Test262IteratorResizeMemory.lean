import ObjectIteratorIndexedView
import Test262ForOfResizeScript
import Test262IteratorIndexedRealm

/-!
Model the mutable test helper's writes and repeated resize operations.
Cell numbers are absolute, beginning at zero. Shrinking followed by
growth never recovers the discarded suffix. Every logical update
refines the byte-level model for both byte orders.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead Witness View)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion observed load)
open TypedArrayResize (format)


/-- The program uses an unshared RAB limited to eight elements. -/
structure Buffer where
  size : Nat
  cell : Nat → Nat

def written (n : Nat) : Buffer := ⟨n,fun i => 2*i⟩
def Buffer.after (s : Buffer) (n : Nat) : Buffer := ⟨n,fun i => if i < s.size then s.cell i else 0⟩
def extent (e : Element) (n : Nat) (h : Bytes) : Block := ⟨n*e.bytes,8*e.bytes,h⟩

structure Image (e : Element) (le : Bool) (s : Buffer) (b : Block) : Prop where
  bound : s.size ≤ 8
  size : b.size = s.size*e.bytes
  max : b.maximum = 8*e.bytes
  atIndex : ∀ i, i < s.size → load e le i b = .primitive (scalar e (s.cell i))

variable {e : Element} {le : Bool} {s : Buffer} {b c : Block} {n i : Nat}

theorem Image.change (image : Image e le s b) (ok : n ≤ 8) :
    ∃ c, Resizable.Resize 0 b (n*e.bytes) true (true,c) ∧ Image e le (s.after n) c := by
  have fits := Nat.mul_le_mul_right e.bytes ok
  rw [← image.max] at fits
  have resized := Resizable.Resize.transferred (id:=0) fits
  refine ⟨_,resized,ok,rfl,image.max,?_⟩
  intro i lt
  have post := Nat.mul_le_mul_right e.bytes (show i+1 ≤ n from lt)
  change _ = Objects.Value.primitive (scalar e (if i < s.size then s.cell i else 0))
  by_cases inside : i < s.size
  · rw [ite_eq_left inside,← image.atIndex i inside]
    apply ForOf.Resize.sameBytes _ post resized
    rw [image.size]
    exact Nat.mul_le_mul_right _ inside
  · rw [ite_eq_right inside]
    apply ForOf.Resize.grownBytes _ post resized
    rw [image.size]
    exact Nat.mul_le_mul_right _ (Nat.le_of_not_lt inside)

def span (e : Element) (n : Nat) : Fixed := ⟨1,0,e,n⟩

-- The existing ten-cell example handles 0..9. The final rewrite of
-- the six-cell example additionally needs the integer ten.
set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 1000000 in
theorem encode_ten (e : Element) :
    ByteConversions.compare (format e) (conversion e 10) (scalar e 10) = true := by
  cases e <;> kernel_rfl

theorem small (e : Element) (lt : i < 11) :
    ByteConversions.Encoded (format e) (conversion e i) (scalar e i) := by
  have ok : ForOf.Resize.exactBelow e 11 = true :=
    Bool.and_eq_true_iff.mpr ⟨encode_ten e,ForOf.Resize.ten e⟩
  have exact := ForOf.Resize.exact_at ok lt
  rw [Nat.mod_eq_of_lt (Nat.lt_trans lt (show 11 < 128 from by decide))] at exact
  exact exact

def Write (e : Element) (le : Bool) (n i : Nat) (h k : Bytes) : Prop :=
  SetRead (span e n) (format e) le i (conversion e (2*i)) (.primitive (scalar e (2*i))) h k

inductive Fill (e : Element) (le : Bool) (n : Nat) : Nat → Bytes → Bytes → Prop
  | empty : Fill e le n 0 h h
  | more : Fill e le n j h t → Write e le n j t k → Fill e le n (j+1) h k

variable {h t k : Bytes} {m : Nat}

theorem fill (e : Element) (le : Bool) (limit : n ≤ 6) (bound : m ≤ n) (h : Bytes) :
    ∃ k, Fill e le n m h k := by
  induction m with
  | zero => exact ⟨h,.empty⟩
  | succ i ih =>
    obtain ⟨t,earlier⟩ := ih (Nat.le_of_succ_le bound)
    have lt := Nat.le_of_succ_le_succ (Nat.le_trans bound limit)
    have within : 2*i < 11 := Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 lt)
    obtain ⟨word,nan,encoded,decoded⟩ := small e within
    obtain ⟨k,store⟩ := (span e n).setRead le (TypedArrayResize.codec e).1 bound encoded decoded t
    exact ⟨k,.more earlier store⟩

theorem Fill.read (run : Fill e le n m h k) (lt : i < m) :
    (span e n).get (format e) le i k = .primitive (scalar e (2*i)) := by
  induction run with
  | empty => cases lt
  | more _ write ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | before
    · subst i; exact write.observed
    obtain ⟨_,_,_,stored,_⟩ := write.effect
    have stable := stored.framed (ForOf.Typed.apart (span e n) le (Nat.ne_of_gt before))
    rw [Fixed.get,stable]
    exact ih before

theorem Fill.image (all : Fill e le n n h k) (small : n ≤ 6) :
    Image e le (written n) (extent e n k) := by
  refine ⟨Nat.le_trans small (by decide),rfl,rfl,?_⟩
  intro i lt
  have read := all.read lt
  rw [Fixed.get,ite_eq_left (show i < (span e n).count from lt)] at read
  exact read
end JsProof.Test262.IteratorResize
