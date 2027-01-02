import FlowClassStringHookCapture
import FlowClassDescriptorDefine

/-! The object used for argument capture is distinct from the
    function itself. The getter variant installs an accessor using the
    descriptor object and the other variants use ordinary assignment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringHook.HookFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode allocate get fire fires)
open RegExpMatch (Lookup)
open RegExpMatch.AccessFlow (checked check_effect)

def provision (mode : Body) : Code Unit :=
  (allocate (proto 0)).bind fun _ =>
  (allocate (secondary mode)).bind fun _ =>
  (allocate {}).bind fun _ => .done ()

theorem provisioned (b) : effect (provision b) StringScripts.initial = some ((),start b) := rfl

def defineHook (k : Key) : Code Unit :=
  (Flow.DescriptorEffect.define .object hooks fire 3 target k (.object 24)).bind fun result =>
    expectTrue (decide (result = .normal target))

theorem define_iff {k h t} : Runs machine (defineHook k) h () t ↔
    Objects.Properties.defineProperty .object hooks h 3 target k (.object 24) =
      some (.normal target,t) := by
  rw [defineHook,Runs.bind_iff]
  constructor
  · rintro ⟨result,_,done,check⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test ..).run.mp check
    cases of_decide_eq_true eq
    exact (Flow.DescriptorEffect.define_iff (hooks := hooks) fires ..).mp done
  intro wrote
  exact ⟨_,_,(Flow.DescriptorEffect.define_iff (hooks := hooks) fires ..).mpr wrote,
    (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def setup (p : Program) : Code Unit :=
  if p.body.accessor then defineHook (property p.method)
  else RegExpMatch.AccessFlow.assign 23 (property p.method) closure

theorem setup_iff {p t} : Runs machine (setup p) (start p.body) () t ↔ Installed p t := by
  rw [setup,Installed]
  dsimp only
  by_cases mode : p.body.accessor = true
  · rw [ite_eq_left mode,ite_eq_left mode,define_iff]
    refine ⟨Objects.Properties.successful_definition,?_⟩
    rintro ⟨d,u,before,after,desc,_,hit,changed,_,rfl⟩
    rw [target,Objects.Properties.defineProperty,desc]
    exact Objects.Properties.applyOne_iff.mpr (.write hit changed)
  rw [ite_eq_right mode,ite_eq_right mode,Flow.Linear.Commands.exact_run
    (RegExpMatch.AccessFlow.assign_effect ..)]
  exact RegExpMatch.AccessFlow.assigned

end JsProof.Test262.StringHook.HookFlow
