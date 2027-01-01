import FlowClassHeritage
import FlowClassDescriptorDefine
import FlowClassMethodEntry
import Test262ClassBuild

/-! Allocate distinct constructor and prototype objects, then use
    DefineOwnProperty to install the back-reference on the prototype.
    This does not dispatch an inherited setter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassBuild.BuildFlow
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

def define (id : ObjectId) (k : Key) (d : Descriptor) : Code Unit :=
  (Flow.DescriptorEffect.apply .object id k (.full d)).bind fun
    | .normal (.object result) => insist (decide (id = result)) (.done ())
    | _ => .blocked "failed class element definition"

theorem define_effect (id k d h) :
    effect (define id k d) h = (ClassBuild.define h id k d).map fun t => ((),t) := by
  rw [define,sequence,effect_of_implements (Flow.DescriptorEffect.apply_iff ..),
    ClassBuild.define,ClassDefinition.install]
  cases Objects.Properties.applyOne .object h id k (.full d) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨status,t⟩
    cases status with
    | normal v =>
      cases v with
      | object result =>
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        cases decide (id = result) <;> rfl
      | _ => rfl
    | _ => rfl

theorem defined {id k d h t} :
    Flow.Runs machine (define id k d) h () t ↔ ClassDefinition.Defined h id k d t := by
  rw [Flow.Linear.runs_iff,define_effect,← ClassBuild.define_iff]
  cases ClassBuild.define h id k d with
  | none => exact ⟨(fun no => nomatch no),(fun no => nomatch no)⟩
  | some u => constructor <;> intro eq <;> cases eq <;> rfl

def allocate (name : String) (parent : Parent) : Code Layout :=
  (make (proto parent)).bind fun base =>
  (make (fn parent name base)).bind fun ctor =>
  .done ⟨ctor,base⟩

theorem allocate_effect (name parent h) :
    effect (allocate name parent) h = some (seed h name parent) := rfl

def build (name : String) (parent : Parent) : Code Layout :=
  (allocate name parent).bind fun cls =>
  (define cls.prototype (key "constructor") (method cls.ctor)).bind fun _ =>
    .done cls

theorem build_effect (name parent h) :
    effect (build name parent) h = ClassBuild.build h name parent := by
  rw [build,sequence,allocate_effect,ClassBuild.build]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,define_effect]
  cases ClassBuild.define (seed h name parent).2 (seed h name parent).1.prototype
    (key "constructor") (method (seed h name parent).1.ctor) <;> rfl

def read (fire : SuperMethod.MethodFlow.Dispatcher) (id : ObjectId) :
    Code (Objects.Completion V) :=
  .read fun h =>
    Flow.OrdinaryAccess.get fire id (key "prototype") (.object id) h.nodes.length

theorem reads {ops : Heritage State} {call : Objects.Calls State}
    {fire : SuperMethod.MethodFlow.Dispatcher}
    (ok : Flow.OrdinaryAccess.Dispatches machine fire call)
    (same : ∀ h id, ops.read h id =
       get call h id (key "prototype") (.object id) h.nodes.length) :
    Reads machine ops (read fire) :=
  Flow.ClassHeritage.ordinary ok same

def extendsClass (id : ObjectId) : Code Parent :=
  (choose (base id) (read noCalls) (.object id)).bind fun
    | .normal parent => .done parent
    | _ => .blocked "invalid class heritage"

theorem extends_effect (id h) :
    effect (extendsClass id) h = extendsParent h id := by
  have ok : Reads machine (base id) (read noCalls) := reads no_calls (fun _ _ => rfl)
  rw [extendsClass,sequence,effect_of_implements (Flow.ClassHeritage.choose_iff ok ..),
    extendsParent]
  cases ClassDefinition.select (base id) h (.object id) with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

end JsProof.Test262.ClassBuild.BuildFlow
