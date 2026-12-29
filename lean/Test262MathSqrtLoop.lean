import Test262MathSqrtRows
import Test262DecimalEquiv

/-!
Execute the complete for loop over the materialized arrays. The increment is Number addition with a correctly rounded result. Both occurrences of each pair element are observed on the same heap. No assumption about decimal rendering is needed for the diagnostic argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSqrt
open JsProof.Values
open Binary64 (units infinity)
open Decimal (scale significandAt significand_parity)
open JsProof.Objects
open ArrayJoin (item)
open Assign (indexKey lengthKey)

def plusOne (v : Number) : Option Number := do
  let (false,n) ← v.finiteUnits | none
  Decimal.ofRatio false (n+scale) scale

theorem increment (bound : i+1 ≤ 2^53) : plusOne (.ofNat i) = some (.ofNat (i+1)) := by
  have input := Number.natural_exact (Nat.le_trans (Nat.le_succ i) bound)
  have output := Decimal.finite_roundtrip (Number.natural_exact bound)
  rw [Nat.succ_mul] at output
  rw [plusOne,input]
  exact output

abbrev Render := Number → Text

def message (showNumber : Render) (x y : Number) : Text :=
  [77,97,116,104,46,115,113,114,116,40] ++ showNumber x ++ [41,32,105,115,32] ++ showNumber y

/-- Diagnostic text is evaluated even on success. The harness's SameValue
    comparison observes only the first two arguments. -/
def same (x y : Number) (_ : Text) := x.sameValue y

structure Call (h : Memory) (a i : Nat) (r : Row) : Prop where
  run : ∃ j x y, DataAt h a (indexKey i) (.object j) ∧
    h.node j = some r.object ∧
    r.argument.Rounded x ∧ r.expected.Rounded y ∧
    DataAt h j (indexKey 0) (box x) ∧ Exact x (root x) ∧ DataAt h j (indexKey 1) (box y) ∧
    DataAt h j (indexKey 0) (box x) ∧ DataAt h j (indexKey 1) (box y) ∧
    ∀ render, same (root x) y (message render x y) = true

theorem call (h : Memory) {rs : Program} (bound : rs.length ≤ Arrays.maxLength)
    (hit : item rs i = some r) (ok : r.Correct) : Call (table h rs).2 (table h rs).1 i r := by
  obtain ⟨j,index,slot⟩ := table_index h bound hit
  obtain ⟨x,y,u,v,_,rootEq⟩ := ok
  obtain ⟨a,b⟩ := pair_reads slot u v
  exact ⟨j,x,y,index,slot,Literal.rounded u,Literal.rounded v,a,exact_iff.mp rfl,b,a,b,
    fun _ => (Number.sameValue_iff _ _).mpr (exact_iff.mpr rootEq)⟩

inductive Loop (h : Memory) (a n : Nat) : Nat → Program → Prop
  | done : DataAt h a lengthKey (box (.ofNat n)) →
      (Number.ofNat i).lt (.ofNat n) = false → Loop h a n i []
  | next : DataAt h a lengthKey (box (.ofNat n)) →
      (Number.ofNat i).lt (.ofNat n) = true → Call h a i r →
      plusOne (.ofNat i) = some (.ofNat (i+1)) → Loop h a n (i+1) tail →
      Loop h a n i (r::tail)

theorem resume (h : Memory) {rs tail : Program} (bound : rs.length ≤ Arrays.maxLength)
    (allRows : ∀ r ∈ tail, Row.Correct r)
    (left : rs.length = i+tail.length)
    (align : ∀ j r, item tail j = some r → item rs (i+j) = some r) :
    Loop (table h rs).2 (table h rs).1 rs.length i tail := by
  have small : rs.length ≤ 2^53 := Nat.le_trans bound (by decide)
  have len := table_length h rs
  induction tail generalizing i with
  | nil =>
    have eq : rs.length = i := left
    refine .done len ?_
    rw [eq,Number.natural_lt (eq ▸ small) (eq ▸ small)]
    exact decide_eq_false (Nat.lt_irrefl _)
  | cons r tail ih =>
    have more : rs.length = i+1+tail.length := by
      rw [Nat.add_assoc,Nat.add_comm 1]; exact left
    have less : i < rs.length := by rw [more];exact Nat.le_add_right _ _
    have exactNext : i+1 ≤ 2^53 := Nat.le_trans less small
    have hit : item rs i = some r := align 0 r rfl
    refine .next len ?_ (call h bound hit (allRows r (.head _))) (increment exactNext)
      (ih (fun _ mem => allRows _ (.tail _ mem)) more ?_)
    · rw [Number.natural_lt (Nat.le_trans (Nat.le_succ _) exactNext) small]
      exact decide_eq_true less
    · intro j x seen
      rw [Nat.add_assoc,Nat.add_comm 1];exact align (j+1) x seen

theorem traversal (h : Memory) {rs : Program} (bound : rs.length ≤ Arrays.maxLength)
    (allRows : ∀ r ∈ rs, Row.Correct r) :
    Loop (table h rs).2 (table h rs).1 rs.length 0 rs := by
  refine resume h bound allRows (Nat.zero_add _).symm ?_
  intro i _ read
  rw [Nat.zero_add]; exact read

end JsProof.Test262.MathSqrt
