import JSourceValues
import JRestoreStringTests

/-! Countermodels for two TLC declarations and the corresponding
correct statements. Both negative instances use -1. There is no need
for a JavaScript conversion or for a foreign arithmetic postulate. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

theorem ByteIndex.absolute_minus_one : (-1 : Int).natAbs = 1 := rfl

theorem ByteIndex.no_abs_le : ¬ (∀ (a : Int) (b : Nat), a ≤ b → a.natAbs ≤ b) := by
  intro all
  have h := all (-1) 0 (by decide)
  exact (by decide : ¬ (1 : Nat) ≤ 0) h

theorem ByteIndex.no_nat_int_eq :
    ¬ (∀ (n : Int) (m : Nat), m = n.natAbs → (m : Int) = n) := by
  intro all
  exact (by decide : (1 : Int) ≠ -1) (all (-1) 1 rfl)

theorem ByteIndex.absolute_iff (a : Int) (b : Nat) :
    a.natAbs ≤ b ↔ -(b : Int) ≤ a ∧ a ≤ b := by omega

theorem ByteIndex.same_sign_iff {n : Int} {m : Nat} (eq : m = n.natAbs) :
    (m : Int) = n ↔ 0 ≤ n := by omega

theorem ByteIndex.magnitude : ((-2147483648 : Int).natAbs : Int) = 2147483648 := rfl

/-- Last two branches of JsPrettyRules.v:5104–5111 after length
lookup. Widening bytes is explicit, and any negative index passes the
upper-bound-only test in the original. -/
def ByteIndex.source (s : Bytes) (i : Int) : Option Descriptor :=
  if (s.length : Int) ≤ i then none
  else some (.data (.primitive (.text (widen (sourceSub s i 1)))) false true false)

/-- Same choice of branch, using the original Lean primitive that
clamps negative offsets to zero. -/
def ByteIndex.reference (s : List Nat) (i : Int) : Option Descriptor :=
  if (s.length : Int) ≤ i then none
  else some (.data (.primitive (.text ((s.drop i.toNat).take 1))) false true false)

theorem ByteIndex.slice (s : Bytes) (i : Int) :
    widen (sourceSub s i 1) = ((widen s).drop i.natAbs).take 1 := by
  simp only [sourceSub,sourceSlice_spec,widen,List.map_take,List.map_drop]
  rfl

theorem ByteIndex.nonnegative (s : Bytes) {i : Int} (h : 0 ≤ i) :
    ByteIndex.source s i = ByteIndex.reference (widen s) i := by
  rw [ByteIndex.source,ByteIndex.reference,ByteIndex.slice,show i.natAbs = i.toNat by omega]
  simp only [widen,List.length_map]

theorem ByteIndex.standard (u : List Nat) {i : Nat} (small : i < Arrays.maxLength) :
    ByteIndex.reference u i = StringIndex.property u (Assign.indexKey i) := by
  by_cases within : i < u.length
  · rw [ByteIndex.reference,ite_eq_right (by omega),Int.toNat_natCast,unitSlice _ _ within,
      indexUnit u small within]
    rfl
  · rw [ByteIndex.reference,ite_eq_left (by omega),indexAbsent u small (Nat.le_of_not_lt within)]

theorem ByteIndex.agrees (s : Bytes) {i : Nat} (small : i < 2147483648) :
    ByteIndex.source s i = StringIndex.property (widen s) (Assign.indexKey i) := by
  rw [ByteIndex.nonnegative _ (by omega)]
  exact ByteIndex.standard _ (by unfold Arrays.maxLength; omega)

theorem ByteIndex.source_outside (s : Bytes) {i : Int} (negative : i < 0)
    (outside : s.length ≤ i.natAbs) :
    ByteIndex.source s i = some (.data (.primitive (.text [])) false true false) := by
  rw [ByteIndex.source,ite_eq_right (by omega),ByteIndex.slice,
    List.drop_eq_nil_of_le (by simpa [widen] using outside)]
  rfl

theorem ByteIndex.first (a : Nat) (u : List Nat) {i : Int} (negative : i < 0) :
    ByteIndex.reference (a :: u) i = some (StringIndex.data a) := by
  rw [ByteIndex.reference,ite_eq_right (by omega),show i.toNat = 0 by omega]
  rfl

theorem ByteIndex.triple {k : Nat} (roundTrip : (signed32 k).natAbs = k)
    (negative : signed32 k < 0) (x : CharCode) (s : Bytes) (small : (x :: s).length ≤ k) :
    ByteIndex.source (x :: s) (signed32 k) =
       some (.data (.primitive (.text [])) false true false) ∧
    ByteIndex.reference (widen (x :: s)) (signed32 k) = some (StringIndex.data x.val) ∧
    StringIndex.property (widen (x :: s)) (Assign.indexKey k) = none := by
  obtain ⟨value,_⟩ := onlyWrappedKey roundTrip negative
  refine ⟨ByteIndex.source_outside _ negative (by omega), ByteIndex.first x.val (widen s) negative,
    indexAbsent _ (by unfold Arrays.maxLength; omega) ?_⟩
  simpa [widen] using small


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.absolute_minus_one
#print axioms JsProof.JSCert.Source.ByteIndex.no_abs_le
#print axioms JsProof.JSCert.Source.ByteIndex.no_nat_int_eq
#print axioms JsProof.JSCert.Source.ByteIndex.absolute_iff
#print axioms JsProof.JSCert.Source.ByteIndex.same_sign_iff
#print axioms JsProof.JSCert.Source.ByteIndex.magnitude
#print axioms JsProof.JSCert.Source.ByteIndex.slice
#print axioms JsProof.JSCert.Source.ByteIndex.nonnegative
#print axioms JsProof.JSCert.Source.ByteIndex.standard
#print axioms JsProof.JSCert.Source.ByteIndex.agrees
#print axioms JsProof.JSCert.Source.ByteIndex.source_outside
#print axioms JsProof.JSCert.Source.ByteIndex.first
#print axioms JsProof.JSCert.Source.ByteIndex.triple
