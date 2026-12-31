import Test262DateSetterEffectsConvert

/-! The entire supplied prefix is converted even after the first NaN.
A repeated assignment is not collapsed into a final register value. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace JsProof.Test262.DateSetterEffects
open Objects Objects.Dates
open Values (Number)
open GeneratorMeta (key V)
open AnnexDate (table Ready)
open DateRealm (Holds)
set_option exponentiation.threshold 4096

def after (w : W) (xs : List Input) := replace w (effects w.heap.extra xs)

inductive Visits (env : Scope) : W → List Input → List V → W → Prop where
  | done : Visits env w [] [] w
  | nanArg {w : W} : Strings.toNumber (strings env) w.heap nan = some (.normal .nan,w.heap) →
      Visits env w xs vs t → Visits env w (.nan::xs) (nan::vs) t
  | objectArg : Coerced env w i x → Visits env (replace w (record w.heap.extra x)) xs vs t →
      Visits env w (.object x::xs) (.object i::vs) t

variable {w t : W} {env : Scope} {xs : List Input} {vs : List V}

theorem visits (h : Active w) (bound : Bound w env xs vs) :
    Visits env w xs vs (after w xs) := by
  induction xs generalizing w vs with
  | nil => cases bound;exact .done
  | cons a xs ih =>
    cases bound with
    | nanArg more => exact .nanArg (nan_arg env w).1 (ih h more)
    | objectArg cb more =>
      exact .objectArg (coerced h cb) (ih (h.replace _) (more.replace _))

theorem Visits.converted (h : Visits env w xs vs t) :
    Converts (coerce env) vs w (.normal (invalids xs)) t := by
  induction h with
  | done => exact .done
  | nanArg _ _ ih => exact .more (c:=.normal _) (nan_arg _ _).2 ih
  | objectArg first _ ih => exact .more (c:=.normal _) first.step ih

theorem visitsAll (h : Active w) (bound : Bound w env xs vs) :
    convert (coerce env) vs w = some (.normal (invalids xs),after w xs) ∧
    (after w xs).heap.extra.trace = (events xs).reverse ++ w.heap.extra.trace :=
  ⟨(visits h bound).converted.eval,trace _ _⟩

theorem supplied_eq {m : Method} (bound : Bound w env xs vs) (nonempty : 0 < xs.length)
    (fit : xs.length ≤ m.arity) : supplied m vs = vs := by
  have n := bound.size
  have size := Nat.le_trans (Nat.le_of_eq n) fit
  have positive := Nat.lt_of_lt_of_eq nonempty n.symm
  cases vs with
  | nil => cases positive
  | cons v vs => exact List.take_of_length_le size

end JsProof.Test262.DateSetterEffects
