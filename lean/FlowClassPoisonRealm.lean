import FlowClassUnboundConstructor
import FlowClassDescriptorDefine
import Test262SuperPoison

/-! A real accessor is installed on Object.prototype. The independent
    controls below exercise both sides through ordinary internal methods
    using the same dispatcher as the tests. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperPoison.PoisonFlow
open Values (Text)
open Objects
open GeneratorMeta (V key num)
open ObjectBox (World State)
open CompoundAccess (plain constant)
open SuperMethod.MethodFlow (Code Answer make layout Dispatcher)
open ObjectBox (Brand)
open Flow.Linear.Commands (receipt)
open Flow.OrdinaryAccess (get get_iff set set_iff)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test onBlocked)
open Flow.Effect (Implements)

def fire (msg : Text) : Dispatcher := fun fn _ _ =>
  if decide (fn = poison) then
    let err : Object := {prototype := some (CompoundEnv.initial.nodes.length+1)}
    (make (err.put (key "message") (.fresh (.primitive (.text msg))))).bind fun i =>
      .done (.throwValue (.object i))
  else .done (.throwValue .undef)

theorem dispatch (msg) : Flow.OrdinaryAccess.Dispatches machine (fire msg) (calls msg) := by
  intro fn self args h out t
  rw [Flow.Linear.runs_iff,fire]
  dsimp only [calls]
  cases decide (fn = poison) <;> rfl

def base (mode : LayoutMode) : Code Unit :=
  (ObjectBox.BoxFlow.function .undef).bind fun err =>
  .read fun h =>
  .write (ObjectBox.put h "Test262Error" err) <|
    (make (ObjectBox.functionObject 0)).bind fun _ =>
    (make (ObjectBox.functionObject 0)).bind fun _ =>
    (make (ObjectBox.functionObject 1)).bind fun _ =>
    (make (ObjectBox.functionObject 0)).bind fun _ =>
    let attrs : Object := {prototype := some root}
    (make (attrs.put (key mode.side.key) (.fresh (.object poison)))).bind fun _ =>
    .read fun t =>
    let proto := (ObjectBox.prototype .ordinary).put (key "toString")
      (.data (.object tagMethod) true false true)
    let final := if mode.legacy then
        proto.put Prototypes.legacyKey (.accessor (some oldGetter) (some oldSetter) false true)
      else proto
    .write (t.setNode root final) (.done ())

theorem base_effect (mode) :
    effect (base mode) CompoundEnv.initial = some ((),before mode) := by
  rw [base,sequence,ObjectBox.BoxFlow.function_effect]
  rfl

def install (mode : LayoutMode) (msg : Text) : Code Answer :=
  (base mode).bind fun _ =>
  .read fun h =>
  Flow.DescriptorEffect.define .object (hooks msg) (fire msg) h.nodes.length
    (.object root) Prototypes.legacyKey (.object descriptor)

theorem install_effect (mode msg) :
    effect (install mode msg) CompoundEnv.initial = some (.normal (.object root),ready mode) := by
  rw [install,sequence,base_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [effect,effect_of_implements (Flow.DescriptorEffect.define_iff
    (hooks := hooks msg) (dispatch msg) ..)]
  exact installed mode msg

theorem getter (annex msg self) :
    let h := ready ⟨annex,.get⟩
    ∃ id t, Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (get (fire msg) root Prototypes.legacyKey self h.nodes.length) h)
      (Flow.VM.start (.done (.throwValue (.object id))) t) ∧
      ObjectBox.read t id (key "message") = some (.primitive (.text msg)) := by
  obtain ⟨id,t,seen,ok⟩ := active_get annex msg self
  exact ⟨id,t,Flow.VM.execution_iff.mpr
    ((get_iff (dispatch msg) ..).mpr (Objects.get_iff.mp seen)),ok⟩

theorem setter (annex msg self value) :
    let h := ready ⟨annex,.set⟩
    ∃ id t, Flow.VM.Trace Flow.Linear.expansion
      (Flow.VM.start (set (fire msg) root Prototypes.legacyKey value self h.nodes.length) h)
      (Flow.VM.start (.done (.throwValue (.object id))) t) ∧
      ObjectBox.read t id (key "message") = some (.primitive (.text msg)) := by
  obtain ⟨id,t,seen,ok⟩ := active_set annex msg self value
  exact ⟨id,t,Flow.VM.execution_iff.mpr
    ((set_iff (dispatch msg) ..).mpr (Objects.set_iff.mp seen)),ok⟩

end JsProof.Test262.SuperPoison.PoisonFlow
