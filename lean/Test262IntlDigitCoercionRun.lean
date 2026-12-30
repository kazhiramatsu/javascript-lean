import Test262IntlDigitCoercionOutcome
import Test262IntlDigitCoercionObserve
import Test262IntlConstructionRun
import ObjectIntlFilterInputs

/-!
Relate array iteration to every constructor, assertion and message conversion in program order. Both iterator projections are passive. The outer row handles do not overlap iterator/result allocations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitCoercion
open Values Objects


open Objects.Intl.Digits.Operand
open IntlLocaleRange (codec)
open Intl
set_option exponentiation.threshold 4096
def iterator := Symbols.Constant.iterator.id

structure Observed (m : Mode) (x : Source) (y : Objects.Value) : Prop where
  extracted : Digits.Pair.Bound iterator x.input y
  gets : Segment codec sym m x (Intl.Options.names .number) (start m x) (after m x)
  converted : Converted codec sym m x
  result : Outcome m x (x.result m)
  ownProperty : Shows m (x.result m)
  toPrimitive : Conversion.Exotic.Converts (convert m x) sym (after m x) none x.input
    (.normal x.primitive,final m x)
  toText : ∃ s, codec.asText x.primitive = some (.normal s) ∧ Text.Representable s ∧ s.length ≤ 100
  equal : x.result m = y
  calls : Logged m x
  trace : (final m x).extra.events = events m x

theorem observedTrial {m t} (ok : Trial.accepted m t = true) :
    Observed m t.input t.expected.value := by
  rw [Trial.accepted,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨Digits.Pair.bound ..,ordered ok.1,converted _ _ ok.1,determined ok.1,shows ..,
    message ..,rendered ok.1,?_,logged ..,?_⟩
  · rw [← ok.2]
    cases m <;> cases t.input <;> rfl
  · cases t.input <;> rfl

def handles (ts : List Trial) := (List.range ts.length).map fun i => Objects.Value.object (300+i)

def verify (p : Program) := decide (p.trials.length ≤ 65) && p.trials.all (Trial.accepted p.mode)

structure Passed (p : Program) : Prop where
  service : IntlConstruction.Selected .number (IntlConstruction.initial .number)
  locale : Intl.Canonical.collectInput Filter.listAPI (Filter.explicit .absent) (.object 9) =
    some (.normal [],Filter.Choice.absent.caller Filter.noArguments)
  table : Intl.Options.Trials.Input iterator (handles p.trials)
  allRows : ∀ t ∈ p.trials, Observed p.mode t.input t.expected.value

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  refine ⟨IntlConstruction.selected (by rfl),(Filter.empty .absent).priority,
    Intl.Options.Trials.materialized _ _ ?_,fun _ ht => observedTrial (ok.2 _ ht)⟩
  rw [handles,List.length_map,List.length_range]
  exact Nat.le_trans ok.1 (by decide)

end JsProof.Test262.IntlDigitCoercion
