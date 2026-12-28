import ObjectStringDispatchReturn
import ObjectStringSeriesUnits

/-! Two receiver methods share a one-argument symbol dispatch.
The arguments have already been evaluated. A present matching
method with a normal return prevents the string fallback. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Protocol.Pair
open Values (Text Number)
variable {S : Type}

inductive Method where
  | matching | search
  deriving Lean.ToExpr

def input (m : Method) (s : Text) (i : ObjectId) : Input :=
  ⟨match m with | .matching => .matching | .search => .search,
    .primitive (.text s),.object i,.undef⟩

theorem arguments (m : Method) (s : Text) (i : ObjectId) :
    (input m s i).actuals = [.primitive (.text s)] := by cases m <;> rfl

theorem returned (m : Method) {ops : Ops S} {s : Text} {h t : Heap S} {i fn : ObjectId}
    (lookup : getV ops h (input m s i) = some (.normal (.object fn),h))
    (available : ops.strings.conversion.callable h (.object fn) = true)
    (invoked : ops.strings.conversion.call h (.object fn) (.object i) [.primitive (.text s)] =
      some (.normal v,t)) (ed : Edition) :
    Executed ed ops (input m s i) h (.normal (some v),t) := by
  have call : Invoked ops (input m s i) (.object fn) h (.normal (some v),t) := by
    have exactArgs : ops.strings.conversion.call h (.object fn) (input m s i).pattern
        (input m s i).actuals = some (.normal v,t) := by rw [arguments];exact invoked
    exact .called (out := (.normal v,t)) rfl available exactArgs
  have got : Fetched ops (input m s i) h (.normal (some v),t) := .normal lookup call
  cases ed <;> cases m <;> exact got

theorem unit (n : Nat) (small : n ≤ 2^53) :
    (Number.ofNat n).finiteUnits = some (false,n*2^1074) ∧
    Series.fromCode (.ofNat n) = some [n % 65536] := by
  refine ⟨Number.natural_exact small,?_⟩
  rw [Series.fromCode,ArraySearch.trunc_nat small]

end JsProof.Objects.Strings.Protocol.Pair
