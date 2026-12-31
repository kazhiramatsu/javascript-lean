import Test262Globals
import Test262Constructors
import Test262ErrorIdentityRealm
import Test262SmGeneratorSyntaxChunks
import ObjectFunctionSurface
import ObjectCountedLoop
import ObjectEnumerate

/-! For a dense, fixed list, relate all entries in source order to
the actual Number guard, read index, increment and final stop.
The body is pure with respect to the index and bound. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinPrototype
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)

inductive Walk (limit : Nat) (body : α → Prop) : Nat → List α → Prop where
  | stop : CountedLoop.compare limit limit = false → Walk limit body limit []
  | next : CountedLoop.compare i limit = true → body x → CountedLoop.Increment i →
      Walk limit body (i+1) xs → Walk limit body i (x::xs)

def Visits (xs : List α) (body : α → Prop) := Walk xs.length body 0 xs

theorem walked {xs : List α} {n i : Nat} {body : α → Prop}
    (step : ∀ x, x ∈ xs → body x)
    (range : i + xs.length = n) (bound : n ≤ 2^53) : Walk n body i xs := by
  induction xs generalizing i with
  | nil =>
    change i = n at range
    cases range
    apply Walk.stop
    rw [CountedLoop.compare,Number.natural_lt bound bound]
    exact decide_eq_false (Nat.lt_irrefl _)
  | cons x xs ih =>
    have more : i+1+xs.length = n := by
      rw [Nat.add_right_comm]
      exact range
    have lt : i+1 ≤ n := more ▸ Nat.le_add_right _ _
    refine .next ?_ (step _ (.head _)) (CountedLoop.exact_increment (Nat.le_trans lt bound))
      (ih (fun _ k => step _ (.tail _ k)) more)
    rw [CountedLoop.compare,Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) bound) bound]
    exact decide_eq_true lt

theorem visits {xs : List α} {body : α → Prop} (bound : xs.length ≤ 2^53)
    (step : ∀ x, x ∈ xs → body x) : Visits xs body :=
  walked step (Nat.zero_add _) bound

theorem all_found {xs : List α} {test : α → Bool} (ok : xs.all test = true)
    (x : α) (hit : x ∈ xs) : test x = true := by
  induction hit with
  | head => exact (Bool.and_eq_true_iff.mp ok).1
  | tail _ _ ih => exact ih (Bool.and_eq_true_iff.mp ok).2

end JsProof.Test262.FunctionBuiltinPrototype
