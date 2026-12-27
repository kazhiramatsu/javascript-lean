import Test262DynamicCoerceMethods
import Test262NumberText

/-!
Use the model's StringNumericLiteral and decimal rendering operations. SameValue governs each assertion and preserves signed zero. The second conversion consults its missing preferred name before invoking the alternate method. A read or conversion failure cannot satisfy the assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCoerce
open Values
open Objects.Conversion (Hint)

def finish : Hint → Datum → Option Datum
  | .number,.number n => some (.number n)
  | .number,.text text => Datum.number <$> NumericText.toNumber text
  | .string,.text text => some (.text text)
  | .string,.number n => Datum.text <$> NumberText.render n
  | _,_ => none

theorem rendered {n s} (ok : finish .string (.number n) = some (.text s)) :
    NumberText.spelling n = s ∧
    finish .number (.text s) = some (.number (NumberText.canonical n)) := by
  obtain ⟨_,out,eq⟩ := Objects.Assign.map_some ok
  cases eq
  obtain ⟨eq,back⟩ := NumberText.render_iff.mp out
  exact ⟨eq,congrArg (Option.map Datum.number) back⟩

def cast (v : View) (hint : Hint) : Option (Datum × Trace) := do
  let (.normal (.primitive d),h) ← full v hint | none
  return (← finish hint d,h.extra)

structure Expected where
  preferred : Datum
  alternate : Datum
  deriving Repr

def same (hint : Hint) (source target : Datum) :=
  match finish hint source with
  | none => false
  | some actual => Harness.same actual target

theorem same_ok {hint source target} (ok : same hint source target = true) :
    finish hint source = some target := by
  unfold same at ok
  cases done : finish hint source with
  | none => rw [done] at ok; cases ok
  | some value =>
    rw [done] at ok
    exact congrArg some ((Harness.same_iff _ _).mp ok)

-- Compile the accepted source shape using the selected pure method.
-- The correspondence below executes both full conversions with traces.
def pair (v : View) (hint : Hint) (e : Expected) : Bool :=
  match v.slot hint,v.slot (other hint) with
  | some s,none =>
    same hint s.result e.preferred && same (other hint) s.result e.alternate
  | _,_ => false

structure Observed (v : View) (hint : Hint) (e : Expected) : Prop where
  direct : cast v hint = some (e.preferred,trace hint true)
  secondary : cast v (other hint) = some (e.alternate,trace (other hint) false)
  method : ∃ s, v.slot hint = some s ∧ v.slot (other hint) = none ∧
    finish hint s.result = some e.preferred ∧ finish (other hint) s.result = some e.alternate

theorem swapped (hint : Hint) : other (other hint) = hint := by cases hint <;> rfl

theorem checked {v hint e} (ok : pair v hint e = true) : Observed v hint e := by
  unfold pair at ok
  cases firstSlot : v.slot hint with
  | none => rw [firstSlot] at ok; cases ok
  | some s =>
    rw [firstSlot] at ok
    cases secondSlot : v.slot (other hint) with
    | some _ => rw [secondSlot] at ok; cases ok
    | none =>
      rw [secondSlot] at ok
      change (_ && _) = true at ok
      rw [Bool.and_eq_true] at ok
      have direct := same_ok ok.1
      have secondary := same_ok ok.2
      have right : v.slot (other (other hint)) = some s := by rw [swapped]; exact firstSlot
      refine ⟨?_,?_,s,firstSlot,secondSlot,direct,secondary⟩
      · unfold cast
        exact Objects.Assign.bind_some_iff.mpr
          ⟨_,first firstSlot,Objects.Assign.bind_some_iff.mpr ⟨_,direct,rfl⟩⟩
      · unfold cast
        exact Objects.Assign.bind_some_iff.mpr
          ⟨_,fallback secondSlot right,Objects.Assign.bind_some_iff.mpr ⟨_,secondary,rfl⟩⟩

theorem Observed.live {root file v hint e} (h : Observed v hint e) (m : Loaded root file v) :
    ∃ s : Slot, v.live.read (methodName hint) = some (.value s.method) ∧
      v.live.read (methodName (other hint)) = some (.value ModuleLive.undef) ∧
      ModuleLive.invoke v.live.slots s.site (.ordinary (.basic s.result)) .apply =
        some (.value (.scalar s.result),v.live.slots) ∧
      finish hint s.result = some e.preferred ∧ finish (other hint) s.result = some e.alternate := by
  obtain ⟨s,yes,no,a,b⟩ := h.method
  refine ⟨s,?_,?_,s.executed _,a,b⟩
  · rw [m.method,yes]; rfl
  · rw [m.method,no]; rfl

end JsProof.Test262.DynamicCoerce
