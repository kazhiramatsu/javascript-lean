import ObjectArraySparseDrain
import ObjectCountedLoop
import Test262FunctionMembership

/-! A private loop counter is inaccessible to the body. The induction follows exact binary64 comparisons and increments, including the final failing test. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionMembershipLoops
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionHeritage (take tight truth tag Picked ordinary hooks readAt)
open FunctionMembership (callable localFn overrideFn method own fn plainObj Defined installed)
open Values (Number)

open CountedLoop (Increment exact_increment)
variable {S : Type}

inductive Runs (limit : Nat) (body : Nat → S → S → Prop) : Nat → S → S → Prop where
  | stop {i s} : CountedLoop.compare i limit = false → Runs limit body i s s
  | more : CountedLoop.compare i limit = true → body i s t → Increment i →
      Runs limit body (i+1) t u → Runs limit body i s u

theorem following {limit} (small : limit ≤ 2^53) {body : Nat → S → S → Prop}
    (path : Nat → S) (aligned : ∀ i, i < limit → body i (path i) (path (i+1)))
    (left : Nat) {i} (sum : i+left = limit) :
    Runs limit body i (path i) (path limit) := by
  induction left generalizing i with
  | zero =>
    have same : i = limit := sum
    subst i
    apply Runs.stop
    rw [CountedLoop.compare,Number.natural_lt small small,decide_eq_false (Nat.lt_irrefl limit)]
  | succ n ih =>
    have next : i+1+n = limit := by rw [Nat.add_assoc,Nat.add_comm 1]; exact sum
    have before : i < limit := by rw [← next]; exact Nat.le_add_right _ _
    have room := Nat.le_trans (Nat.succ_le_of_lt before) small
    refine .more ?_ (aligned i before) (exact_increment room) (ih next)
    rw [CountedLoop.compare,Number.natural_lt (Nat.le_trans (Nat.le_succ i) room) small,
      decide_eq_true before]

theorem visits {limit} (small : limit ≤ 2^53) {body : Nat → S → S → Prop}
    (path : Nat → S) (aligned : ∀ i, i < limit → body i (path i) (path (i+1))) :
    Runs limit body 0 (path 0) (path limit) :=
  following small path aligned limit (Nat.zero_add _)

end JsProof.Test262.FunctionMembershipLoops
