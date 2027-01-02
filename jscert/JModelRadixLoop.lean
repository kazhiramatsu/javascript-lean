import JModelRadixSequence
import Test262RadixAlphabetRead

/-!
Compile the two dependent loop counters in row order. The outer bound
is inclusive. At a given radix the digit equal to that radix is excluded.
This statement covers all admitted bounds independently of loop size.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RadixLoop
open Test262 Test262.NumberRadix NumberRadix.Alphabet
open Objects.Strings.Series (single addition)
open RadixCall (block block_iff sequenceLog Observer)
open AsyncMachine (Ends)
variable {p : Alphabet.Program} {r i : Nat}

def rows (f : Nat → List NumberRadix.Command) :
    Nat → Nat → List NumberRadix.Command
  | _,0 => []
  | start,n+1 => f start ++ rows f (start+1) n

theorem appended {x y : List NumberRadix.Command} :
    (x ++ y).all NumberRadix.Command.check = true ↔
      x.all NumberRadix.Command.check = true ∧ y.all NumberRadix.Command.check = true := by
  induction x with
  | nil => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩
  | cons a xs ih =>
    rw [List.cons_append,List.all_cons,List.all_cons,Bool.and_eq_true,Bool.and_eq_true,ih,
      and_assoc]

theorem rows_iff {f : Nat → List NumberRadix.Command} {start n : Nat} :
    (rows f start n).all NumberRadix.Command.check = true ↔
      ∀ i, start ≤ i → i < start + n → (f i).all NumberRadix.Command.check = true := by
  induction n generalizing start with
  | zero =>
    exact ⟨fun _ _ lo hi => (Nat.not_lt_of_ge lo hi).elim,fun _ => rfl⟩
  | succ n ih =>
    rw [rows,appended,ih,Nat.succ_add,Nat.add_succ]
    constructor
    · rintro ⟨first,tail⟩ i lo hi
      cases Nat.eq_or_lt_of_le lo with
      | inl eq => exact eq ▸ first
      | inr larger => exact tail i larger hi
    · intro all
      exact ⟨all start (Nat.le_refl _) (Nat.lt_succ_of_le (Nat.le_add_right ..)),
        fun i lo hi => all i (Nat.le_trans (Nat.le_succ _) lo) hi⟩

def digit (p : Alphabet.Program) (r i : Nat) : NumberRadix.Command :=
  ⟨.primitive (.ofNat i),.numeric (.ofNat r),.equal [i+p.shift]⟩

theorem digit_iff (bounds : Bounds p) (hit : Active p r i) :
    (digit p r i).check = true ↔ Compared p r i := by
  have small := (limits bounds hit).2.1
  have high : i+p.shift < 65536 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt small) bounds.2.2.2.2) (by decide)
  have unit := single high
  have shift := unit.2.2.2
  rw [NumberRadix.Command.check,decide_eq_true_eq]
  change Alphabet.call r i = some (.text [i+p.shift]) ↔ _
  constructor
  · intro ok
    refine ⟨counters bounds hit,addition (Nat.le_of_lt high),unit,?_⟩
    rw [shift,ok]
    rfl
  · intro ok
    rw [ok.equal,shift]
    rfl

def inputs (p : Alphabet.Program) :=
  rows (fun radix => rows (fun x => [digit p radix x]) p.start (radix-p.start))
    p.first (p.last+1-p.first)

theorem all_digits (bounds : Bounds p) :
    (inputs p).all NumberRadix.Command.check = true ↔
      ∀ r i, Active p r i → Compared p r i := by
  rw [inputs,rows_iff,Nat.add_sub_of_le (Nat.le_trans bounds.2.2.1 (Nat.le_succ _))]
  constructor
  · intro all r i hit
    have row := rows_iff.mp (all r hit.1 (Nat.lt_succ_of_le hit.2.1))
    have low := Nat.le_trans (Nat.le_of_lt bounds.2.1) hit.1
    rw [Nat.add_sub_of_le low] at row
    exact (digit_iff bounds hit).mp (Bool.and_eq_true_iff.mp (row i hit.2.2.1 hit.2.2.2)).1
  · intro all r lo hi
    apply rows_iff.mpr
    rw [Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt bounds.2.1) lo)]
    intro i start stop
    have active : Active p r i := ⟨lo,Nat.le_of_lt_succ hi,start,stop⟩
    exact Bool.and_eq_true_iff.mpr ⟨(digit_iff bounds active).mpr (all r i active),rfl⟩

def Executed (p : Alphabet.Program) :=
  Bounds p ∧ ∀ (dispatch : Observer) history,
    Ends (block dispatch (inputs p)) history () (sequenceLog history (inputs p))

theorem executed : Alphabet.Verified p ↔ Executed p := by
  unfold Alphabet.Verified Executed
  refine and_congr_right fun b => ?_
  rw [← all_digits b]
  exact ⟨fun ok _ _ => block_iff.mpr ⟨ok,rfl⟩,
    fun ok => (block_iff.mp (ok (fun _ _ _ h => (.typeError,h)) [])).1⟩

end JsProof.JSCert.Registered.RadixLoop
