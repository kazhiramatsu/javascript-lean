import FlowClassOverridePrepare

/-! A constructor override uses the freshly allocated constructor
    itself. Other overrides allocate a distinct function after installing
    the ordinary constructor property on the prototype. -/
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

def seed (target : Target) (parent : Parent) : Code (Layout × ObjectId) :=
  if target = .constructor then
    (ClassBuild.BuildFlow.allocate target.ctorName parent).bind fun cls => .done (cls,cls.ctor)
  else
    (ClassBuild.BuildFlow.build target.ctorName parent).bind fun cls =>
      (make (ObjectBox.functionObject 0)).bind fun id => .done (cls,id)

theorem seed_effect (target parent h) :
    effect (seed target parent) h =
      (ClassOverride.seed target parent h).map fun r => ((r.1,r.2.1),r.2.2) := by
  rw [seed,ClassOverride.seed]
  by_cases yes : target = .constructor
  · rw [ite_eq_left yes,ite_eq_left yes,sequence,ClassBuild.BuildFlow.allocate_effect]
    rfl
  · rw [ite_eq_right yes,ite_eq_right yes,sequence,ClassBuild.BuildFlow.build_effect]
    cases ClassBuild.build h target.ctorName parent <;> rfl

def site (target : Target) : Code Site :=
  (prepare target).bind fun r =>
  (extendsClass r.id).bind fun parent =>
  fetch (target.parent parent) fun owner =>
  (seed target parent).bind fun s =>
    .read fun h => .done ⟨r,parent,s.1,owner,s.2,h⟩

theorem site_effect (target) :
    effect (site target) SuperErrors.initial = target.setup.map fun s => (s,s.heap) := by
  rw [site,sequence,prepare_effect,Target.setup]
  cases ClassOverride.prepare target with
  | none => rfl
  | some r =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,extends_effect]
    cases ClassBuild.extendsParent r.heap r.id with
    | none => rfl
    | some pair =>
      rcases pair with ⟨parent,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases target.parent parent with
      | none => rfl
      | some owner =>
        dsimp only [fetch,Option.bind_some]
        rw [sequence,seed_effect]
        cases ClassOverride.seed target parent t <;> rfl

def install (target : Target) (s : Site) : Code Unit :=
  ClassBuild.BuildFlow.define (target.owner s.cls) (key target.name) (method s.fn)

def setup (target : Target) : Code Site :=
  (site target).bind fun s =>
  (ClassBuild.BuildFlow.found (target.owner s.cls) (key target.name) (s.prior target)).bind fun _ =>
  (install target s).bind fun _ => .done s

theorem setup_effect (target) :
    effect (setup target) SuperErrors.initial = ClassOverride.setup target := by
  rw [setup,sequence,site_effect,ClassOverride.setup]
  cases target.setup with
  | none => rfl
  | some s =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    rw [sequence,ClassBuild.BuildFlow.found_effect]
    rw [← Site.overrides]
    cases s.overrides target
    · rfl
    rw [ite_eq_left rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,install,ClassBuild.BuildFlow.define_effect,Site.install]
    cases ClassBuild.define s.heap (target.owner s.cls) (key target.name) (method s.fn) <;> rfl

end JsProof.Test262.ClassOverride.OverrideFlow
