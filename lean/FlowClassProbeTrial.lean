import FlowClassProbeVerify

/-! A successful invocation requires the actual argument list, the
    operation completion and a successful verification on the same heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentProbes.ProbeFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements isolate)
open Flow.Linear.Query (Reads)
open ArgumentScripts.MapFlow (Code)

open Flow.Linear.Query (Observes)
open ArgumentScripts.MapFlow (inputs inputs_effect)

def checkResult (strict helper : Bool) (test : Check) (out : Reply) : Code Bool :=
  .read fun h => insist (!h.extra.invalid) <|
  match test,out with
  | .throws,_ => .done (abrupt out)
  | .completes,.normal _ => .done true
  | .truthy,.normal v => .done (Objects.Properties.truthy v)
  | .same e,.normal v => matchesValue v e
  | .field slot e,.normal v => field v slot e
  | .verifyEnumerable slot expected,.normal v => visibleTest helper v slot expected
  | .throwsOnWrite slot,.normal v => tryWrite strict v slot
  | _,_ => .done false

theorem verify_effect (strict helper test out h) :
    Observes h (checkResult strict helper test out) (verify helper strict test (out,h)) := by
  unfold checkResult verify
  apply Observes.guard
  intro _
  cases out with
  | normal v =>
    cases test with
    | same => exact (matches_effect ..).observes
    | field => exact field_effect ..
    | verifyEnumerable => exact (visible_effect ..).observes
    | throwsOnWrite => exact try_effect ..
    | _ => rfl
  | _ => cases test <;> rfl

def trial (strict helper : Bool) (p : Probe) : Code Bool :=
  (inputs p.actuals).bind fun vs =>
  insist (decide (vs.length ≤ Arrays.maxLength)) <|
  (activate strict vs).bind fun _ =>
  (operation strict p.operation).bind (checkResult strict helper p.check)

theorem trial_effect (strict helper p) :
    Observes initial (trial strict helper p) (observe strict helper p) := by
  rw [trial,observe]
  have args := inputs_effect initial p.actuals
  rw [Observes,sequence,args]
  cases p.actuals.mapM scalarValue with
  | none => rfl
  | some vs =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    apply Observes.guard
    intro _
    rw [Observes,sequence,activated]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply Observes.after (operation_effect ..)
    exact fun _ _ => verify_effect ..

theorem trial_iff {strict helper p} :
    (∃ t, Runs machine (trial strict helper p) initial true t) ↔
      Observed strict helper p :=
  (trial_effect ..).exists_run.trans observe_iff

end JsProof.Test262.ArgumentProbes.ProbeFlow
