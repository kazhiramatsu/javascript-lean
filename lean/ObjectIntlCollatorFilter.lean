import ObjectArrayDenseFilter
import ObjectIntlCollatorData

/-!
Only the observed finite domain is tailored. Primary weights are
ASCII base letters. The data projection records the distinction of case,
acute and tilde for this sample. The filter predicate tests strict
numeric equality to zero and thus also accepts negative zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorFilter
open Values (Text Number)
open ArrayCallback (boolean)
open ArrayCallback.DenseFilter (keep)
open CollatorSort (Order chars)
open CollatorData (values)

inductive Level where
  | base | accent | casing | variant
  deriving Repr, Lean.ToExpr, DecidableEq

def Level.name : Level → String
  | .base => "base"
  | .accent => "accent"
  | .casing => "case"
  | .variant => "variant"

def levels : List Level := [.base,.accent,.casing,.variant]

def features (n : Nat) : Nat × Bool × Nat :=
  if n = 193 then (97,true,1)
  else if n = 225 then (97,false,1)
  else if n = 227 then (97,false,2)
  else if 65 ≤ n ∧ n ≤ 90 then (n+32,true,0)
  else (n,false,0)

def unit (level : Level) (n : Nat) : Text :=
  let (base,upper,accent) := features n
  match level with
  | .base => [base]
  | .accent => [base,accent]
  | .casing => [base,if upper then 1 else 0]
  | .variant => [base,if upper then 1 else 0,accent]

def weight (level : Level) (s : Text) := s.flatMap (unit level)
def choose (level : Level) (target x : Text) :=
  decide (weight level x = weight level target)
def callback (o : Order) (target : Text) (v : Value) :=
  boolean ((o.compare (chars v) target).strictEqual (Number.ofNat 0))

def Supports (o : Order) (k : Level) (target : Text) (xs : List Text) :=
  ∀ x ∈ xs, (o.compare x target).strictEqual (Number.ofNat 0) = choose k target x

variable {o : Order} {k : Level} {target : Text} {xs : List Text}

theorem selected (data : Supports o k target xs) :
    (values xs).filter (keep (callback o target)) =
    values (xs.filter (choose k target)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have first : keep (callback o target) (Compare.text x) = choose k target x := by
      change ArrayCallback.truth (boolean ((o.compare x target).strictEqual (Number.ofNat 0))) = _
      rw [data x (.head _)]
      cases choose k target x <;> rfl
    have rest := ih (fun _ m => data _ (.tail _ m))
    change (Compare.text x::values xs).filter (keep (callback o target)) = _
    rw [List.filter_cons,List.filter_cons,first]
    by_cases yes : choose k target x = true
    · rw [ite_eq_left yes,ite_eq_left yes,rest];rfl
    · rw [ite_eq_right yes,ite_eq_right yes,rest]

theorem callbackResult (o : Order) (target x : Text) (a : Strings.allowed x = true)
    (b : Strings.allowed target = true) (ops : Strings.Ops Unit) (h : Heap Unit) (self) :
    CollatorSort.invoke ops h o self (Compare.text x) (Compare.text target) =
      some (.normal (o.compare x target),h) := by
  rw [CollatorSort.invoke,Compare.asText a]
  change Outcome.after (Strings.toText ops h (Compare.text target)) _ = _
  rw [Compare.asText b];rfl

end JsProof.Objects.Intl.CollatorFilter
