import Test262RegExpArray

/-! Single-use RegExp literals. The value observed by the Script
may be the direct completion, a projected array element, or a fresh
array followed by field and iteration checks. Expected values enter
the execution only after the receiver has returned normally. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLiteral
open Objects
open Values (Datum Text)
open StringScripts (World)
open RegExpCursor (Method)
open RegExpExecArguments (read Saw saw)

inductive Goal where
  | same (d : Datum)
  | negated
  | found
  | field (k : Key) (d : Datum)
  | array (want : RegExpArray.Expected)
  deriving Lean.ToExpr

structure Call where
  method : Method
  input : Datum
  goal : Goal
  deriving Lean.ToExpr

def observe (h : World) : Objects.Value → Goal → Option World
  | .primitive d,.same want => if Harness.same d want then some h else none
  | .primitive d,.negated => if d.truth then none else some h
  | .object _,.found => some h
  | .object i,.field k want => if read h i k want then some h else none
  | .object i,.array want => RegExpArray.validate h i want
  | _,_ => none

inductive Observed (h : World) : Objects.Value → Goal → World → Prop where
  | same : Harness.same d want = true → Observed h (.primitive d) (.same want) h
  | negated : d.truth = false → Observed h (.primitive d) .negated h
  | found : Objects.Value.object i ≠ .primitive .null → Observed h (.object i) .found h
  | field : Saw h i k d → Observed h (.object i) (.field k d) h
  | array : RegExpArray.Validated h i want t → Observed h (.object i) (.array want) t

theorem observed (ok : observe h v g = some t) : Observed h v g t := by
  unfold observe at ok
  split at ok
  · split at ok
    next pass => cases ok;exact .same pass
    next => cases ok
  · split at ok
    next => cases ok
    next pass => cases ok;exact .negated (Bool.eq_false_iff.mpr pass)
  · cases ok;exact .found (by intro eq;cases eq)
  · split at ok
    next pass => cases ok;exact .field (saw pass)
    next => cases ok
  · exact .array (RegExpArray.validated ok)
  · cases ok

theorem preserved (seen : Observed h v g t)
    (noArray : ∀ a, g ≠ .array a) : t = h := by
  cases seen with
  | array => exact False.elim (noArray _ rfl)
  | _ => rfl

end JsProof.Test262.RegExpLiteral
