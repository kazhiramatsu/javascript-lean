import FlowClassOverridePrepare

/-! Setting the base function's prototype to null leaves the function
    constructible. The derived prototype therefore has a null parent
    while the base body still runs with the supplied argument. -/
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

def initializeFn : Code ObjectId :=
  (generated .undef).bind fun id =>
  .read fun h => fetch (h.node id) fun fn =>
  let sized := fn.put (key "length") (ObjectBox.lengthDescriptor 1)
  let named := sized.put (key "name") (.data (str "A") false false true)
  .write (h.setNode id named) <|
  .read fun t => .write (put t "A" (.object id)) (.done id)

theorem initialize_effect (p : NullTrial) : effect initializeFn p.start = p.initialFn := by
  rw [initializeFn,sequence,generated_effect,NullTrial.initialFn,generated_shape]
  dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
  cases (ObjectBox.generated p.start .undef).2.node p.start.nodes.length <;> rfl

def setupNull : Code (ObjectId × Layout) :=
  initializeFn.bind fun base =>
  (field base "prototype" (.primitive .null)).bind fun _ =>
  (extendsClass base).bind fun parent =>
  insist (decide (parent = ⟨base,none⟩)) <|
  (ClassBuild.BuildFlow.build "C" parent).bind fun layout => .done (base,layout)

theorem setup_null_effect (p : NullTrial) :
    effect setupNull p.start = p.setup.map fun r => ((r.1,r.2.1),r.2.2) := by
  rw [setupNull,sequence,initialize_effect,NullTrial.setup]
  cases p.initialFn with
  | none => rfl
  | some pair =>
    rcases pair with ⟨id,h⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,field_effect]
    cases ClassDefault.putField h id "prototype" (.primitive .null) with
    | none => rfl
    | some t =>
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
      rw [sequence,extends_effect]
      cases ClassBuild.extendsParent t id with
      | none => rfl
      | some r =>
        rcases r with ⟨parent,w⟩
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (parent = ⟨id,none⟩)
        · rfl
        dsimp only [insist,guard,Option.pure_def]
        rw [ite_eq_left rfl,ite_eq_left rfl]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [sequence,ClassBuild.BuildFlow.build_effect]
        cases ClassBuild.build w "C" parent <;> rfl

def parentBody (p : NullTrial) (args : List V) (nt : ObjectId) : Code ObjectId :=
  (ClassDefault.DefaultFlow.constructBase .empty args nt).bind fun self =>
  .read fun t =>
  .write (put t "invoked" (flag p.assign)) <|
  .read fun u =>
  .write (put u "savedArg" (ClassDefault.argument args)) <|
  (field self "prop" (num p.constant)).bind fun _ => .done self

theorem parent_effect (p args nt h) :
    effect (parentBody p args nt) h = p.parentBody h args nt := by
  rw [parentBody,sequence,ClassDefault.DefaultFlow.base_effect,NullTrial.parentBody]
  cases ClassDefault.base .empty h args nt with
  | none => rfl
  | some pair =>
    rcases pair with ⟨self,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    rw [sequence,field_effect,NullTrial.effects]
    cases ClassDefault.putField (put (put t "invoked" (flag p.assign)) "savedArg"
      (ClassDefault.argument args)) self "prop" (num p.constant) <;> rfl

def create (p : NullTrial) (base : ObjectId) (cls : Layout) : Code ObjectId :=
  ClassBuild.BuildFlow.forward cls.ctor base (parentBody p) [num p.argument] cls.ctor

theorem create_effect (p base cls h) :
    effect (create p base cls) h = p.make base cls h :=
  ClassBuild.BuildFlow.forward_effect (call := p.parentBody) (parent_effect p) ..

end JsProof.Test262.ClassOverride.OverrideFlow
