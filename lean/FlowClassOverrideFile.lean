import FlowClassOverrideNull
import FlowClassOverrideTrial

/-! Exact final worlds for inherited-method overrides and for
    derived construction with a null prototype on the base. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassOverride.OverrideFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape extendsClass extends_effect)
open ClassDefault.DefaultFlow (field field_effect)

def runNull (p : NullTrial) : Code Unit :=
  setupNull.bind fun r =>
  (create p r.1 r.2).bind fun self =>
  .read fun t =>
  .write (put t "instance" (.object self)) <|
  .read fun w =>
  insist (decide (ObjectBox.lookup w "invoked" = some (flag p.invoked))) <|
  insist (decide (ObjectBox.lookup w "savedArg" = some (num p.saved))) <|
  fetch (ObjectBox.lookup w "instance") fun
    | .object id =>
      (Flow.OrdinaryAccess.get noCalls id (key "prop") (.object id) w.nodes.length).bind fun
        | .normal result => insist (decide (result = num p.field)) (.done ())
        | _ => .blocked "field read failed"
    | _ => .blocked "instance unavailable"

theorem null_effect (p) :
    effect (runNull p) p.start = p.run.map fun t => ((),t) := by
  rw [runNull,sequence,setup_null_effect,NullTrial.run]
  cases p.setup with
  | none => rfl
  | some triple =>
    rcases triple with ⟨base,cls,h⟩
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,create_effect]
    cases p.make base cls h with
    | none => rfl
    | some pair =>
      rcases pair with ⟨self,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
      let w := put t "instance" (.object self)
      cases decide (ObjectBox.lookup w "invoked" = some (flag p.invoked))
      · rfl
      cases decide (ObjectBox.lookup w "savedArg" = some (num p.saved))
      · rfl
      dsimp only [insist,guard,Option.pure_def]
      repeat rw [ite_eq_left rfl]
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases ObjectBox.lookup w "instance" with
      | none => rfl
      | some v =>
        cases v with
        | object id =>
          dsimp only [fetch,Option.bind_some]
          rw [sequence,effect_of_implements (Flow.OrdinaryAccess.get_iff no_calls ..)]
          cases Objects.get plain.calls w id (key "prop") (.object id) w.nodes.length with
          | none => rfl
          | some pair =>
            rcases pair with ⟨status,u⟩
            cases status with
            | normal result =>
              dsimp only [Option.bind_eq_bind,Option.bind_some]
              cases decide (result = num p.field) <;> rfl
            | _ => rfl
        | _ => rfl

def realm : Program → World
  | .inherit .. => SuperErrors.initial
  | .parentNull p => p.start

def compile : Program → Code Unit
  | .inherit target _ n want => trial target n want
  | .parentNull p => runNull p

theorem compiled (strict p) :
    effect (compile p) (realm p) = (p.run strict).map fun t => ((),t) := by
  cases p with
  | inherit target _ n want => exact trial_effect target n want
  | parentNull p => exact null_effect p

def Executed (p : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (compile p) (realm p))
    (Flow.VM.start (.done ()) t)

theorem executed_iff {strict p t} :
    Executed p t ↔ Passed strict p t := by
  rw [Executed,Flow.Linear.trace_iff,compiled strict,← run_iff]
  cases p.run strict with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p t, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Executed p t

theorem pass_iff {strict effective} :
    Pass strict effective ↔ ClassOverride.Pass strict effective := by
  constructor
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mp h⟩
  · rintro ⟨ts,p,t,l,r,h⟩
    exact ⟨ts,p,t,l,r,executed_iff.mpr h⟩

end JsProof.Test262.ClassOverride.OverrideFlow
