import Test262TypedRABLengthGetter

/-!
The division operator delegates to the binary64 arithmetic model. Only
whole quotients or Math.floor of finite nonnegative numbers can become
expected counts. Additions, products and differences in admitted scripts
use small natural operands with no underflow or loss of precision.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayFamily (Visits address)
open Resizable (Block)
open KeyedTable.Read (Reader Atom take word)
open IteratorResize.Read (nat)

set_option exponentiation.threshold 4096
open Compound.ArithmeticNumber (quotient)
open TypedGetter (Returned)
open TypedArrayBrands (number)

def rounded (x : Number) : Option Nat := do
  let (sign,units) ← x.finiteUnits
  guard (!sign)
  return units / 2^1074

def Floor (x : Number) (k : Nat) :=
  ∃ u, x.finiteUnits = some (false,u) ∧ k * 2^1074 ≤ u ∧ u < (k+1) * 2^1074

theorem rounded_ok {x k} (ok : rounded x = some k) : Floor x k := by
  obtain ⟨⟨sign,u⟩,fin,rest⟩ := unpack ok
  cases sign with
  | true => cases rest
  | false =>
    cases rest
    have pos : 0 < 2^1074 := Nat.pow_pos (by decide)
    exact ⟨u,fin,Nat.div_mul_le_self _ _,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)⟩

def divide (w n : Nat) (floor : Bool) : Option Nat := do
  let x ← quotient (.ofNat n) (.ofNat w)
  if floor then return ← rounded x
  let m := n/w
  guard (decide (x = .ofNat m))
  return m

def Divided (w n : Nat) (floor : Bool) (k : Nat) :=
  ∃ x, quotient (.ofNat n) (.ofNat w) = some x ∧ if floor then Floor x k else x = .ofNat k

theorem divided {w n f k} (ok : divide w n f = some k) : Divided w n f k := by
  obtain ⟨x,q,rest⟩ := unpack ok
  refine ⟨x,q,?_⟩
  cases f with
  | true => exact rounded_ok rest
  | false =>
    obtain ⟨_,g,h⟩ := unpack rest
    cases h
    change x = .ofNat (n/w)
    exact of_decide_eq_true (guarded g)

def minus (n offset : Nat) (useOffset : Bool) : Option Nat := do
  if !useOffset then return n
  guard (decide (offset ≤ n))
  return n-offset

def Amount.eval (w offset : Nat) (saved : Option Nat) : Amount → Option Nat
  | .plain n => some n
  | .scaled n => some (n*w)
  | .offset => some offset
  | .difference n => minus n offset true
  | .divided n off => do divide w (← minus n offset off) false
  | .saved mul => do
    let k ← saved
    return if mul then k*w else k

def holds (s : Shape) (w n offset : Nat) (saved : Option Nat) (t : Check) : Bool :=
  match t.expected.eval w offset saved with
  | some k => decide (s.read w n t.getter = some k)
  | none => false

def Holds (s : Shape) (e : Element) (n offset : Nat) (saved : Option Nat) (t : Check) :=
  ∃ k, t.expected.eval e.bytes offset saved = some k ∧
    Returned (s.layout e) (.live n) t.getter (number k)

theorem holds_ok {s e n offset saved t} (ok : holds s (Element.bytes e) n offset saved t = true) :
    Holds s e n offset saved t := by
  unfold holds at ok
  cases eq : t.expected.eval e.bytes offset saved with
  | none => rw [eq] at ok;cases ok
  | some k =>
    rw [eq] at ok
    exact ⟨k,eq,read (of_decide_eq_true ok)⟩

inductive Tests (s : Shape) (e : Element) (n offset : Nat) (saved : Option Nat) : List Check → Prop
  | done : Tests s e n offset saved []
  | step : Holds s e n offset saved t → Tests s e n offset saved rest → Tests s e n offset saved (t::rest)

theorem tested {s e n offset saved ts} (ok : List.all ts (holds s (Element.bytes e) n offset saved) = true) :
    Tests s e n offset saved ts := by
  induction ts with
  | nil => exact .done
  | cons _ _ ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .step (holds_ok first) (ih rest)

def runBody (s : Shape) (w size : Nat) : Body → Bool
  | .simple ts => ts.all (holds s w size s.offset s.fixed)
  | .branch limit yes no => (if w = limit then yes else no).all (holds s w size s.offset none)
  | .floored n off ts =>
    match minus n s.offset off with
    | none => false
    | some input =>
      match divide w input true with
      | none => false
      | some k => ts.all (holds s w size s.offset (some k))

inductive Executed (s : Shape) (e : Element) (size : Nat) : Body → Prop
  | simple : Tests s e size s.offset s.fixed ts → Executed s e size (.simple ts)
  | branch : Tests s e size s.offset none (if e.bytes = limit then yes else no) →
      Executed s e size (.branch limit yes no)
  | floored : minus n s.offset off = some input → Divided e.bytes input true k →
      Tests s e size s.offset (some k) ts → Executed s e size (.floored n off ts)

theorem executed {s e size b} (ok : runBody s (Element.bytes e) size b = true) :
    Executed s e size b := by
  cases b with
  | simple ts => exact .simple (tested ok)
  | branch x y z => exact .branch (tested ok)
  | floored n off ts =>
    rw [runBody] at ok
    cases h : minus n s.offset off with
    | none => rw [h] at ok;cases ok
    | some input =>
      rw [h] at ok
      dsimp only at ok
      cases q : divide e.bytes input true with
      | none => rw [q] at ok;cases ok
      | some k =>
        rw [q] at ok
        exact .floored h (divided q) (tested ok)
end JsProof.Test262.TypedRABLength
