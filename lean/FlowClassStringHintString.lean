import FlowClassStringHintArgument

/-! Composition rule for ordinary String operands. Resolve the global binding before the argument, then re-enter conversion on the returned heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHint.HintFlow
open Objects
open Flow.Linear (effect machine insist expectTrue Confirms fetch)
open StringScripts (World State)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCreation (boxes)

open Flow.UnicodeSchedule (createString creation_iff)
open Flow.Linear.Gate (receiving)
open RegExpMatch.AccessFlow (load load_effect)
open PrimitiveHome (key)

variable {r : Strings.Creation.Realm State} {m : Flow.Coercion.Methods State Empty Empty}

def applyPlan (r : Strings.Creation.Realm State) (m : Flow.Coercion.Methods State Empty Empty)
    (mode : Bool) (arg : Code V) : OutcomeCode V :=
  (load 36 (key "String")).bind fun fn =>
  if fn = .object r.ctor then
    arg.bind fun v =>
      insist (ordinary v) (createString fire m r mode (.supplied v none))
  else .blocked "the global binding does not denote String"

theorem make_effect (reads : Flow.OrdinaryAccess.Dispatches machine fire r.getter)
    (casts : Flow.Coercion.Models machine m r.ops.conversion) (mode a h) :
    effect (createString fire m r mode a) h = Strings.Creation.run r h mode a := by
  apply Flow.Linear.effect_of_implements
  intro _ _ _
  exact (creation_iff reads casts).trans Strings.Creation.run_iff.symm

theorem apply_effect (reads : Flow.OrdinaryAccess.Dispatches machine fire r.getter)
    (casts : Flow.Coercion.Models machine m r.ops.conversion) {x : Code V} {arg : Evaluate}
    (eval : ∀ h, effect x h = arg h) (mode h) :
    effect (applyPlan r m mode x) h = applyString r h mode arg := by
  rw [applyPlan,applyString]
  apply receiving (load_effect ..)
  intro fn t
  dsimp only
  by_cases found : fn = .object r.ctor
  · rw [ite_eq_left found,ite_eq_left found]
    apply receiving (eval t)
    intro v u
    dsimp only [insist]
    cases ordinary v with
    | true => exact make_effect reads casts _ _ _
    | false => rfl
  rw [ite_eq_right found,ite_eq_right found]
  rfl

theorem apply_iff (reads : Flow.OrdinaryAccess.Dispatches machine fire r.getter)
    (casts : Flow.Coercion.Models machine m r.ops.conversion) {x : Code V} {arg : Evaluate}
    (eval : ∀ h, effect x h = arg h) {mode h out t} :
    Flow.Runs machine (applyPlan r m mode x) h out t ↔ Applied r h mode arg (out,t) := by
  rw [Flow.Linear.runs_iff,apply_effect reads casts eval]
  exact ⟨applied,Applied.run⟩

end JsProof.Test262.StringHint.HintFlow
