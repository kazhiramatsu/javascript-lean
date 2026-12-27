import Test262ForOfResizeCodec

/-!
Ordered SetElement writes with no intervening resize. Every earlier
element is preserved. The resulting invariant talks about physical
bytes rather than materializing an array again after a length change.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Element Fixed SetRead Witness View)
open JsProof.Objects.Resizable (Block)
open TypedArrayResize (format)

inductive Seed (e : Element) (little : Bool) : Nat → Bytes → Bytes → Prop
  | empty : Seed e little 0 h h
  | step : Seed e little n h t → Write e little n t k → Seed e little (n+1) h k

variable {e : Element} {little : Bool} {n i : Nat} {h t k : Bytes}

theorem fill (e : Element) (little : Bool) (bound : n ≤ 10) (h : Bytes) :
    ∃ k, Seed e little n h k := by
  induction n with
  | zero => exact ⟨h,.empty⟩
  | succ n ih =>
    obtain ⟨t,earlier⟩ := ih (Nat.le_of_succ_le bound)
    obtain ⟨last,write⟩ := put e little bound t
    exact ⟨last,.step earlier write⟩

theorem stable (write : Write e little n t k) (lt : i < n) :
    (array e).get (format e) little i k = (array e).get (format e) little i t := by
  obtain ⟨_,_,_,stored,_⟩ := write.effect
  have same := stored.framed (Typed.apart (array e) little (Nat.ne_of_gt lt))
  rw [Fixed.get,Fixed.get,same]

theorem Seed.read (run : Seed e little n h k) (lt : i < n) :
    (array e).get (format e) little i k = .primitive (scalar e i) := by
  induction run with
  | empty => cases lt
  | step _ write ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq | before
    · subst i; exact write.observed
    · exact (stable write before).trans (ih before)

/-- True at allocation and for one successful resize, where a grown
suffix has never been written. Positions are absolute element indices. -/
def sample (i : Nat) : Nat := if i < 10 then i else 0

def load (e : Element) (little : Bool) (i : Nat) (b : Block) : Objects.Value :=
  (format e).decode (((array e).span little i).read b.data)

def Image (e : Element) (little : Bool) (b : Block) : Prop :=
  ∀ i, (i+1)*e.bytes ≤ b.size → load e little i b = .primitive (scalar e (sample i))

def initial (e : Element) (h : Bytes) : Block :=
  ⟨10*e.bytes,20*e.bytes,h⟩

theorem seeded (run : Seed e little 10 h k) : Image e little (initial e k) := by
  intro i room
  have lt : i < 10 := Nat.le_of_mul_le_mul_right room e.positive
  have stored := run.read lt
  have valid : i < (array e).count := lt
  rw [Fixed.get,ite_eq_left valid] at stored
  rw [sample,ite_eq_left lt]
  exact stored

end JsProof.Test262.ForOf.Resize
