import FlowClassCallFailure

/-! The handler requires failure at the designated super-call stage
    and distinguishes a retained old this binding from a first call
    whose constructor did not finish. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperCalls.CallFlow
open Objects (ObjectId)
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open SuperErrors (Expected)
open SuperMethod.MethodFlow (Code noCalls no_calls layout make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

def inspect (e : Entry) (site : Failure) (want : Expected) : Code Unit :=
  .read fun w =>
    insist (site.effect w) <|
    fetch (ObjectBox.lookup w "caught") fun actual =>
    SuperErrors.ErrorFlow.compare want actual e.thrown

def recover (e : Entry) (site : Failure) (want : Expected) (why : Why) : Code Unit :=
  (handle why).bind fun err =>
  save "caught" err <|
    (leave site).bind fun _ => inspect e site want

theorem recover_effect (e site want why t) :
    effect (recover e site want why) t =
      ((do
        let (err,u) ← Why.caught t why
        let w ← Failure.endBody (put u "caught" err) site
        guard (Failure.effect w site)
        let actual ← ObjectBox.lookup w "caught"
        guard (want.agrees w actual e.thrown)
        return w) : Option World).map (fun u => ((),u)) := by
  rw [recover,sequence,handle_effect]
  cases Why.caught t why with
  | none => rfl
  | some r =>
    rcases r with ⟨err,u⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [save_effect,sequence,leave_effect]
    cases Failure.endBody (put u "caught" err) site with
    | none => rfl
    | some w =>
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
      rw [inspect,effect]
      cases Failure.effect w site
      · rfl
      cases ObjectBox.lookup w "caught" with
      | none => rfl
      | some actual =>
        change effect (SuperErrors.ErrorFlow.compare want actual e.thrown) w = _
        rw [SuperErrors.ErrorFlow.compare_effect]
        change _ = ((guard (want.agrees w actual e.thrown) : Option Unit) >>=
          fun _ => some w).map _
        cases want.agrees w actual e.thrown <;> rfl

def failure (site : Failure) (want : Expected) : Code Unit :=
  (tries site).bind fun e =>
  (start e site).bind fun _ =>
  (invoke e.plan).bind fun
    | .stopped atStage why =>
      insist (decide (atStage = site.stage)) (recover e site want why)
    | _ => .blocked "not the expected constructor failure"

theorem failure_effect (site want) :
    effect (failure site want) SuperErrors.initial =
      (site.test want).map fun u => ((),u) := by
  unfold failure Failure.test
  rw [sequence,tries_effect]
  cases site.tries with
  | none => rfl
  | some e =>
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,start_effect]
    cases site.start e with
    | none => rfl
    | some h =>
      dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,invoke_effect]
      cases e.plan.run h with
      | mk status t =>
        cases status with
        | stopped atStage why =>
          dsimp only [Option.bind_eq_bind,Option.bind_some]
          cases decide (atStage = site.stage)
          · rfl
          exact recover_effect e site want why t
        | _ => rfl

end JsProof.Test262.SuperCalls.CallFlow
