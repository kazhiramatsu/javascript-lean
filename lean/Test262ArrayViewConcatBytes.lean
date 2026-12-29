import Test262ArrayViewConcatItems
import Test262TypedArrayResizeBytes
import Test262ForOfTypedBytes
import ObjectArrayConcatBranches
import ObjectTypedArrayNaturals

/-!
One store to each live cell. Both construction paths have separate
backing blocks and the later writes frame the first block. Every
supported element codec yields the exact input Number on either
agent byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open Arrays (maxLength)
open CountedLoop (value Increment)
open DataViews (Bytes zeros)
open TypedArrayResize (format codec)
open ArrayConcat.Indexed (Input Expanded SameObjectTwice expanded paired)
open TypedArrays.Naturals (Exact)
set_option exponentiation.threshold 4096

def provided (a : Fixed) (little : Bool) (h : Bytes) (len : Nat) : Input :=
  ⟨a.count,len,fun i => a.get (format a.kind) little i h⟩

def Image (a : Fixed) (little : Bool) (xs : Nat → Nat) (h : Bytes) :=
  ∀ i, i < a.count → a.get (format a.kind) little i h = value (xs i)

inductive Writes (a : Fixed) (little : Bool) (xs : Nat → Nat) (start : Bytes) :
    Nat → Bytes → Prop where
  | begin : Writes a little xs start 0 start
  | step {h k i} : Writes a little xs start i h →
      SetRead a (format a.kind) little i (value (xs i)) (value (xs i)) h k →
      Writes a little xs start (i+1) k

variable {a b : Fixed} {little : Bool} {xs : Nat → Nat} {h k : Bytes} {i : Nat}

theorem Writes.framed (ok : Writes a little xs h i k)
    (ne : b.buffer ≠ a.buffer) (j : Nat) :
    b.get (format b.kind) little j k = b.get (format b.kind) little j h := by
  induction ok with
  | begin => rfl
  | step _ latest ih => exact (latest.distinct ne _ _).trans ih

theorem Writes.read (ok : Writes a little xs h i k) :
    ∀ j, j < i → a.get (format a.kind) little j k = value (xs j) := by
  induction ok with
  | begin => exact fun _ no => (Nat.not_lt_zero _ no).elim
  | @step u v i steps latest ih =>
    intro j inside
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ inside) with eq | lt
    · subst j; exact latest.observed
    obtain ⟨_,_,_,effect,_⟩ := latest.effect
    have stable := effect.framed (ForOf.Typed.apart a little (Nat.ne_of_gt lt))
    have held := ih j lt
    rw [Fixed.get] at held
    rw [Fixed.get,stable]
    exact held

theorem stores (a : Fixed) (little : Bool) (start : Bytes)
    (exact : ∀ i, i < a.count → Exact (format a.kind) (xs i)) :
    ∃ k, Writes a little xs start a.count k ∧ Image a little xs k := by
  have many : ∀ m, m ≤ a.count → ∃ k, Writes a little xs start m k := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨_,.begin⟩
    | succ i ih =>
      intro lt
      obtain ⟨h,steps⟩ := ih (Nat.le_of_lt lt)
      obtain ⟨u,written⟩ := TypedArrays.Naturals.store a (codec _).1 lt (exact _ lt) little h
      exact ⟨u,.step steps written⟩
  obtain ⟨endState,steps⟩ := many a.count (Nat.le_refl _)
  exact ⟨endState,steps,steps.read⟩

def direct (e : Element) (n : Nat) : Fixed := ⟨1,3,e,n⟩
def fromItems (e : Element) (n : Nat) : Fixed := ⟨4,5,e,n⟩

/-- The values in items and the first typed target come from the
same right-hand side. All stores complete before construction from
the dense items array. No callbacks run during its iteration. -/
inductive Filling (a : Fixed) (little : Bool) (xs : Nat → Nat) :
    Nat → Bytes → Prop where
  | begin : Filling a little xs 0 zeros
  | step {h k : Bytes} {i : Nat} : Filling a little xs i h → CountedLoop.compare i a.count = true →
      Increment i → i < maxLength →
      (∀ j, prior xs (i+1) j = if j = i then some (value (xs i)) else prior xs i j) →
      SetRead a (format a.kind) little i (value (xs i)) (value (xs i)) h k →
      Filling a little xs (i+1) k

theorem Writes.filling {m : Nat} (ok : Writes a little xs zeros m h)
    (short : a.count ≤ maxLength) : Filling a little xs m h := by
  induction ok with
  | begin => exact .begin
  | @step h k i before last ih =>
    have top : a.count ≤ 2^53 := Nat.le_trans short (by decide)
    have lt := last.index
    have cmp : CountedLoop.compare i a.count = true := by
      rw [CountedLoop.compare,Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) top)
        top,decide_eq_true lt]
    exact .step ih cmp (CountedLoop.exact_increment (Nat.le_trans lt top))
      (Nat.lt_of_lt_of_le lt short) (inserted xs i) last

structure Constructed (e : Element) (n : Nat) (little : Bool) (xs : Nat → Nat)
    (h k : Bytes) : Prop where
  byLength : Filling (direct e n) little xs n h
  exit : CountedLoop.compare n n = false
  iterator : Items xs n
  byItems : Writes (fromItems e n) little xs h n k
  first : Image (direct e n) little xs k
  reads : ∀ i, i < n → ArrayJoin.item (elements xs 0 n) i = some ((fromItems e n).get (format e) little i k)
  second : Image (fromItems e n) little xs k

theorem emitted (e : Element) (n : Nat) (little : Bool) (bounded : n ≤ maxLength)
    (exact : ∀ i, i < n → Exact (format e) (xs i)) :
    ∃ h k, Constructed e n little xs h k := by
  obtain ⟨h,first,before⟩ := stores (xs:=xs) (direct e n) little zeros exact
  obtain ⟨k,second,after⟩ := stores (xs:=xs) (fromItems e n) little h exact
  have small : n ≤ 2^53 := Nat.le_trans bounded (by decide)
  refine ⟨h,k,first.filling bounded,?_,collected xs bounded,second,?_,?_,after⟩
  · rw [CountedLoop.compare,Number.natural_lt small small,
      decide_eq_false (Nat.lt_irrefl _)]
  · intro j lt
    exact (second.framed (b:=direct e n) (show 3 ≠ 5 by decide) j).trans (before _ lt)
  · intro i lt
    rw [present xs 0 n i lt,Nat.zero_add]
    exact congrArg some (after _ lt).symm
end JsProof.Test262.ArrayViewConcat
