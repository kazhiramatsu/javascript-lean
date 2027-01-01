import FlowClassExtendsPrepare
import FlowClassHeritageApply

/-! Read a configurable prototype accessor. Its counter update occurs
    in the getter dispatch. The preflight checks representability only
    and never commit a second update to the VM store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ClassExtends.ExtendsFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain)
open SuperMethod.MethodFlow (Code noCalls no_calls make)
open Flow.Linear (emit effect machine effect_of_implements fetch insist lookup test)
open ObjectBox (Brand)
open Objects.ClassDefinition (Parent Heritage method)
open Flow.ClassHeritage (choose Reads)
open ClassBuild.BuildFlow (generated generated_effect generated_shape)
open SuperMethod.MethodFlow (Dispatcher)
open Flow.OrdinaryAccess (Dispatches)
open Flow.ClassHeritage (choose_iff)
open Flow.Linear renaming sequence → seq_effect
open ClassBuild.BuildFlow (found found_effect)
open ClassDefault.DefaultFlow (bump bump_effect)

def installGetter (id : ObjectId) : Code ObjectId :=
  (generated .undef).bind fun fn =>
  (accessor id fn false true).bind fun _ => .done fn

theorem getter_effect (id h) :
    effect (installGetter id) h = ClassExtends.installGetter h id := by
  rw [installGetter,seq_effect,generated_effect,ClassExtends.installGetter,generated_shape]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [seq_effect,accessor_effect]
  cases ClassExtends.accessor (ObjectBox.generated h .undef).2 id h.nodes.length false true <;> rfl

def counting (v : V) : Dispatcher := fun _ _ _ =>
  Flow.Linear.onBlocked ((bump "calls").bind fun _ => .done (.normal v))
    (.done (.throwValue .undef))

theorem counting_iff (v) : Dispatches machine (counting v) (countCall v) := by
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff]
  change effect (Flow.Linear.onBlocked _ _) h = _ ↔
    some (countCall v fn recv args h) = some (out,t)
  rw [Flow.Linear.onBlocked,effect,Flow.Linear.resume_effect,seq_effect,bump_effect,countCall]
  cases ClassDefault.increment h "calls" <;> rfl

def counted (id : ObjectId) (v : V) : Code (Objects.Completion Parent) :=
  (installGetter id).bind fun fn =>
  (found id (key "prototype") (ownGetter id fn)).bind fun _ =>
  .read fun t =>
  insist (ClassDefault.increment t "calls").isSome <|
    choose (countOps id v) (ClassBuild.BuildFlow.read (counting v)) (.object id)

theorem counted_effect (id v h) :
    effect (counted id v) h = count h id v := by
  have ok : Reads machine (countOps id v) (ClassBuild.BuildFlow.read (counting v)) :=
    ClassBuild.BuildFlow.reads (counting_iff v) (fun _ _ => rfl)
  rw [counted,seq_effect,getter_effect,count]
  cases ClassExtends.installGetter h id with
  | none => rfl
  | some pair =>
    rcases pair with ⟨fn,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [seq_effect,found_effect]
    cases decide (search t id (key "prototype") t.nodes.length = some (some (ownGetter id fn)))
    · rfl
    dsimp only [guard,Option.pure_def]
    rw [ite_eq_left rfl,ite_eq_left rfl]
    dsimp only [Option.bind_eq_bind,Option.bind_some,effect]
    cases ClassDefault.increment t "calls" with
    | none => rfl
    | some w => exact effect_of_implements (choose_iff ok (.object id)) t

theorem counted_trace {id v h out t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (counted id v) h)
      (Flow.VM.start (.done out) t) ↔ Counted h id v out t := by
  rw [Flow.Linear.trace_iff,counted_effect,count_iff]

end JsProof.Test262.ClassExtends.ExtendsFlow
