import FlowClassOverrideContrast

/-! A static member uses its constructor receiver. An instance member
    uses the object constructed by the default derived constructor.
    Reading the overriding method precedes checking the call binding. -/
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

def receiver (target : Target) (s : Site) : Code ObjectId :=
  if target.isStatic then .done s.cls.ctor else
  ClassBuild.BuildFlow.forward s.cls.ctor s.base.id (ClassDefault.DefaultFlow.constructBase .empty)
    [] s.cls.ctor

theorem receiver_effect (target s h) :
    effect (receiver target s) h = ClassOverride.receiver target s h := by
  rw [receiver,ClassOverride.receiver]
  cases target.isStatic
  · exact ClassBuild.BuildFlow.forward_effect
      (call := ClassDefault.base .empty) (ClassDefault.DefaultFlow.base_effect .empty) ..
  · rfl

def invoke (s : Site) (n id : Nat) (fn self : V) : Code V :=
  insist (decide (fn = .object s.fn)) <|
  insist (decide (self = .object id)) (.done (num n))

theorem invoke_effect (s n id fn self h) :
    effect (invoke s n id fn self) h = ClassOverride.invoke s n id h fn self := by
  rw [invoke,ClassOverride.invoke]
  cases decide (fn = .object s.fn) <;> cases decide (self = .object id) <;> rfl

def observe (target : Target) (s : Site) (id n want : Nat) : Code Unit :=
  if target = .constructor then .done () else
  .read fun h =>
    (Flow.OrdinaryAccess.get noCalls id (key target.name) (.object id) h.nodes.length).bind fun
      | .normal fn =>
        (invoke s n id fn (.object id)).bind fun v => insist (decide (v = num want)) (.done ())
      | _ => .blocked "inherited getter failed"

theorem observe_effect (target s id n want h) :
    effect (observe target s id n want) h =
      (ClassOverride.observe target s h id n want).map fun t => ((),t) := by
  rw [observe,ClassOverride.observe]
  by_cases isCtor : target = .constructor
  · rw [ite_eq_left isCtor,ite_eq_left isCtor]; rfl
  rw [ite_eq_right isCtor,ite_eq_right isCtor,effect,sequence,
    effect_of_implements (Flow.OrdinaryAccess.get_iff no_calls ..)]
  cases Objects.get plain.calls h id (key target.name) (.object id) h.nodes.length with
  | none => rfl
  | some pair =>
    rcases pair with ⟨result,t⟩
    cases result with
    | normal fn =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,invoke_effect]
      cases ClassOverride.invoke s n id t fn (.object id) with
      | none => rfl
      | some answer =>
        rcases answer with ⟨v,u⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (v = num want) <;> rfl
    | _ => rfl

def trial (target : Target) (n want : Nat) : Code Unit :=
  (setup target).bind fun s =>
  (receiver target s).bind fun id => observe target s id n want

theorem trial_effect (target n want) :
    effect (trial target n want) SuperErrors.initial =
      (ClassOverride.trial target n want).map fun t => ((),t) := by
  rw [trial,sequence,setup_effect,ClassOverride.trial]
  cases ClassOverride.setup target with
  | none => rfl
  | some pair =>
    rcases pair with ⟨s,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,receiver_effect]
    cases ClassOverride.receiver target s h with
    | none => rfl
    | some result => exact observe_effect target s result.1 n want result.2

end JsProof.Test262.ClassOverride.OverrideFlow
