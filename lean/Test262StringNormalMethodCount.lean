import Test262StringNormalMethodRealm
import ObjectRegExpNest
import ObjectArrayJoinPlan

/-! Repeated String addition to two independent local bindings. The
loop invariant proves that every intermediate size and increment fits.
Only the final UTF-16 strings need to be presented to normalization. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringNormalMethod
open Objects
open Strings
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto getter)
open StringNormalize (site)
open StringCalls (ops origin)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpTemplate (text)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpNest (copies append_copy size)

inductive Built (a b : Text) (limit : Nat) : Nat → Text → Text → Prop where
  | start : Built a b limit 0 [] []
  | next : Built a b limit i u v → (Number.ofNat i).lt (.ofNat limit) = true →
      ArrayJoin.append u a = some x → ArrayJoin.append v b = some y →
      RegExpFactory.Incremented i → Built a b limit (i+1) x y

theorem concatenated (short : i+1 ≤ n) (safe : n * a.length ≤ 9007199254740991) :
    ArrayJoin.append (copies a i) a = some (copies a (i+1)) := by
  apply ArrayJoin.append_iff.mpr
  refine ⟨?_,(append_copy _ _).symm⟩
  rw [size,← Nat.succ_mul]
  exact Nat.le_trans (Nat.mul_le_mul_right _ short) safe

theorem built (small : n ≤ 2^53)
    (left : n * a.length ≤ 9007199254740991) (right : n * b.length ≤ 9007199254740991)
    (hi : i ≤ n) : Built a b n i (copies a i) (copies b i) := by
  induction i with
  | zero => exact .start
  | succ i ih =>
    have limited := Nat.le_trans hi small
    exact .next (ih (Nat.le_of_succ_le hi))
      ((Number.natural_lt (Nat.le_of_succ_le limited) small).trans (decide_eq_true hi))
      (concatenated hi left) (concatenated hi right) (RegExpFactory.incremented limited)

structure Count where
  left : Text
  right : Text
  iterations : Nat
  form : Text
  deriving Lean.ToExpr

def counted (h : World) (x : Count) : Option World :=
  if x.iterations ≤ 2^53 ∧ x.iterations * x.left.length ≤ 9007199254740991 ∧
      x.iterations * x.right.length ≤ 9007199254740991 then
    invoke h (text (copies x.left x.iterations)) (some (text x.form))
      (copies x.right x.iterations)
  else none

structure Counted (h : World) (x : Count) (t : World) : Prop where
  variables : Built x.left x.right x.iterations x.iterations
    (copies x.left x.iterations) (copies x.right x.iterations)
  stops : (Number.ofNat x.iterations).lt (.ofNat x.iterations) = false
  observed : Invoked h (text (copies x.left x.iterations)) (some (text x.form))
    (copies x.right x.iterations) t

theorem complete (ok : counted h x = some t) : Counted h x t := by
  unfold counted at ok
  split at ok
  next yes =>
    obtain ⟨small,left,right⟩ := yes
    exact ⟨built small left right (Nat.le_refl _),
      (Number.natural_lt small small).trans (decide_eq_false (Nat.lt_irrefl _)),invoked ok⟩
  next => cases ok

end JsProof.Test262.StringNormalMethod
