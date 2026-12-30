import ObjectRegExpQuery
import ObjectRegExpMatches
import ObjectRegExpReplace
import ObjectRegExpSplit

/-! Each of four symbol-named RegExp methods rejects a non-object
receiver before any operation on the subject or second argument.
The argument values and all supplied callbacks are arbitrary. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReceiver

inductive Method where
  | matching | replace | search | split
  deriving Lean.ToExpr, DecidableEq, Repr

def primitive : Value → Bool
  | .object _ => false
  | _ => true

def Rejects (m : Method) (h : Heap S) (v : Value) :=
  match m with
  | .matching => ∀ ops arg, RegExpMatches.Executed ops h v arg (.typeError,h)
  | .replace => ∀ ops render arg sub,
      RegExpReplace.Executed ops render h v arg sub (.typeError,h)
  | .search => ∀ ops arg, RegExpQuery.Executed ops h v arg (.typeError,h)
  | .split => ∀ ops arg lim, RegExpSplit.Applied ops h v arg lim (.typeError,h)

theorem rejected (m : Method) (h : Heap S) (ok : primitive v = true) :
    Rejects m h v := by
  cases v with
  | object => cases ok
  | primitive | symbol =>
    cases m with
    | matching => exact fun _ _ => rfl
    | replace => exact fun _ _ _ _ => rfl
    | search => exact fun _ _ => rfl
    | split => exact fun _ _ _ => rfl

theorem always (h : Heap S) (ok : primitive v = true) :
    (∀ ops arg, RegExpMatches.run ops h v arg = some (.typeError,h)) ∧
    (∀ ops render arg sub, RegExpReplace.run ops render h v arg sub = some (.typeError,h)) ∧
    (∀ ops arg, RegExpQuery.run ops h v arg = some (.typeError,h)) ∧
    (∀ ops arg lim, RegExpSplit.run ops h v arg lim = some (.typeError,h)) :=
  ⟨fun ops arg => RegExpMatches.run_iff.mpr (rejected .matching h ok ops arg),
    fun ops render arg sub => RegExpReplace.run_iff.mpr (rejected .replace h ok ops render arg sub),
    fun ops arg => RegExpQuery.run_iff.mpr (rejected .search h ok ops arg),
    fun ops arg lim => RegExpSplit.run_iff.mpr (rejected .split h ok ops arg lim)⟩

end JsProof.Objects.RegExpReceiver
