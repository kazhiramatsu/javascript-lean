import Test262AtomicWindowIndex

/-!
Single writer on a fixed Int32Array over a private shared block. Twenty ordinary fill stores precede each atomic store and the SC read performed by wait. The proof is independent of byte order and prior state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicWindow
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (inspected)
open AtomicViews (Generator span layout indexOf)
open AtomicSuspend (finish2023 mismatch timed)
open AtomicImmediate (choose omitted)
open AtomicViews (History fill)
open AtomicNotify (Waiter)

def fmt := TypedArrayResize.format .int32

def lane (little : Bool) (i : Nat) := span .int32 little i

def clear (little : Bool) : List Nat → Bytes → Bytes
  | [],h => h
  | i :: slots,h => clear little slots ((lane little i).write 0 h)

def writes := fill (.number 0)

theorem clears (little : Bool) (slots : List Nat) (valid : ∀ i ∈ slots, i < 20)
    (h : Bytes) :
    History .int32 little h (writes slots) (clear little slots h) := by
  induction slots generalizing h with
  | nil => exact .nil
  | cons i xs ih =>
    exact .cons (.shared (valid i (.head _)) (.write rfl) True.intro)
      (ih (fun j mem => valid j (.tail i mem)) _)

theorem distinct (little : Bool) (diff : i ≠ j) : (lane little i).Apart (lane little j) := by
  change 0 ≠ 0 ∨ i*4+32+4 ≤ j*4+32 ∨ j*4+32+4 ≤ i*4+32
  have ordered : ∀ {m n : Nat}, m < n → m*4+32+4 ≤ n*4+32 := by
    intro m n prior
    rw [Nat.add_right_comm,← Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right 4 prior) 32
  rcases Nat.lt_or_gt_of_ne diff with h|h
  · exact .inr (.inl (ordered h))
  · exact .inr (.inr (ordered h))

theorem clear_frame (little : Bool) (slots : List Nat) (h : Bytes) (b : Span)
    (away : ∀ i ∈ slots, (lane little i).Apart b) :
    b.read (clear little slots h) = b.read h := by
  induction slots generalizing h with
  | nil => rfl
  | cons i xs ih =>
    rw [clear,ih _ (fun j mem => away j (.tail i mem))]
    exact ((lane little i).stores 0 h).framed (away i (.head _))

theorem clear_known (little : Bool) (slots : List Nat) (h : Bytes) (j : Nat)
    (inside : j ∈ slots ∨ (lane little j).read h = 0) :
    (lane little j).read (clear little slots h) = 0 := by
  induction slots generalizing h with
  | nil => exact inside.resolve_left (fun hm => by cases hm)
  | cons i xs ih =>
    apply ih
    have atHead : i = j → (lane little j).read ((lane little i).write 0 h) = 0 := by
      intro eq
      subst i
      exact (lane little j).roundtrip h 0 (show 0 < 256^4 by decide)
    rcases inside with inside | old
    · cases inside with
      | head => exact .inr (atHead rfl)
      | tail _ mem => exact .inl mem
    · right
      match Nat.decEq i j with
      | .isTrue h => exact atHead h
      | .isFalse diff => exact (((lane little i).stores 0 h).framed (distinct little diff)).trans old

def contains (n : Nat) : List Nat → Bool
  | [] => false
  | x::xs => decide (n = x) || contains n xs

theorem contains_mem (yes : contains n xs = true) : n ∈ xs := by
  induction xs with
  | nil => cases yes
  | cons x xs ih =>
    rcases (Bool.or_eq_true _ _).mp yes with head|later
    · have same : n = x := of_decide_eq_true head
      subst x
      exact .head _
    · exact .tail _ (ih later)

def covers (xs : List Nat) : Nat → Bool
  | 0 => true
  | n+1 => contains n xs && covers xs n

theorem covered (ok : covers xs n = true) (valid : i < n) : i ∈ xs := by
  induction n with
  | zero => cases valid
  | succ n ih =>
    obtain ⟨head,tail⟩ := (Bool.and_eq_true _ _).mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ valid) with same | smaller
    · subst i
      exact contains_mem head
    · exact ih tail smaller

theorem clear_seen (little : Bool) (h : Bytes) (j : Nat) (valid : j < 20) :
    (lane little j).read (clear little (List.range 20) h) = 0 :=
  clear_known little _ h j (.inl (covered rfl valid))

def reset (little : Bool) (h : Bytes) := clear little (List.range 20) h

def put (atomic : Bool) (n : Nat) : Record :=
  ⟨⟨.write atomic (.number n),.discard⟩,0,⟨.write,n,n⟩⟩

def probe (word : Nat) : Record := inspected ⟨false,true,20⟩ word

def initial (little : Bool) (h : Bytes) := (lane little 0).write 0 h

def opening (little : Bool) (h : Bytes) : List Record :=
  [{put false 0 with prior := (lane little 0).read h}, probe 0, probe 0]

theorem start (little : Bool) (h : Bytes) :
    Serial fmt (lane little 0) (opening little h) h (initial little h) ∧
    (lane little 0).read (initial little h) = 0 := by
  have seen : (lane little 0).read (initial little h) = 0 :=
    (lane little 0).roundtrip h 0 (show 0 < 256^4 by decide)
  exact ⟨.cons rfl ⟨.write rfl,rfl⟩ (.cons seen ⟨.read,rfl⟩ (.cons seen ⟨.read,rfl⟩ .nil)),seen⟩

def update (little : Bool) (g : Generator) (h : Bytes) :=
  (lane little g.index).write 37 (reset little h)

def pair := [put true 37,probe 37]

theorem stored (little : Bool) (g : Generator) (h : Bytes) :
    Serial fmt (lane little g.index) pair (reset little h) (update little g h) ∧
    (lane little g.index).read (update little g h) = 37 := by
  have zero := clear_seen little h g.index g.bound
  have now : (lane little g.index).read (update little g h) = 37 :=
    (lane little g.index).roundtrip _ 37 (show 37 < 256^4 by decide)
  exact ⟨.cons zero ⟨.write rfl,rfl⟩ (.cons now ⟨.read,rfl⟩ .nil),now⟩

theorem changed_only (little : Bool) (g : Generator) (h : Bytes) (i : Nat) (valid : i < 20) :
    (lane little i).read (update little g h) = if g.index = i then 37 else 0 := by
  split
  next same => subst i; exact (stored little g h).2
  next diff =>
    exact (((lane little g.index).stores 37 (reset little h)).framed (distinct little diff)).trans
      (clear_seen _ _ i valid)

theorem events (little : Bool) (g : Generator) :
    let a := lane little g.index
    AtomicCell.events true fmt a pair =
      [⟨.seqCst,true,a,none,some 37⟩,⟨.seqCst,true,a,some 37,none⟩] := rfl

end JsProof.Test262.AtomicWindow
