import JModelModuleGoalRead
import JModelModuleIndirectCell
import JModelModuleNamespaceRead
import FlowModuleEffects

/-!
Resolve the caller, the default export containing a nested import,
and a passive leaf from their supplied names and source texts.
The namespace object stays in the base store when the overlay changes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.IndirectRead
open Test262 Test262.DynamicIndirect
open Flow (Runs System)
open Flow.Linear (machine)
open Modules (File)
open Values (Text)
variable {W Q R : Type} {sys : System W Q R} {s : W}
  {strict : Bool} {src : String} {p : DynamicIndirect.Program}
  {root middle leaf : File} {q : Trial} {path : Text} {x : Export} {state : Extended}

theorem caller_iff :
    Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicIndirect.parse src) s p s ↔
      Parsed strict src p := by
  rw [GoalRead.read_iff,and_iff_left rfl]
  constructor
  · intro h
    apply both _ strict
    cases strict with
    | false => exact h
    | true => rw [Runtime.tokenize_strict] at h; exact h
  · exact fun h => h.reads

def Sent (path : Text) (x : Export) (state : Extended) :=
  ModuleEffectsComposition.Evaluated (model path) [x] x.name state ∧
    (∃ env, Runs machine (DynamicActiveComposition.capability (.literal path)
      DynamicReuse.ordinary.options) ((),{}) 0 ((),(DynamicIndirect.start path env).calls) ∧
      Runs machine (IndirectCell.nested x.name x.nested) (DynamicIndirect.start path env) () state) ∧
    ModuleLive.lookup x.db x.name "default" = some (.found (key x.name)) ∧
    ModuleLive.lookup x.db x.name "then" = some .absent ∧
    state.cell ⟨x.name,ModuleLive.namespaceKey⟩ =
      some (.regular (.direct false (some (.space x.name)))) ∧
    Runs machine (IndirectCell.readDefault x) state (.promise 1) state

theorem sent_iff : Sent path x state ↔ Issued path x state := by
  rw [Sent,ModuleEffectsComposition.evaluated_iff,IndirectCell.read_iff,and_iff_left rfl]
  constructor
  · rintro ⟨linked,⟨env,_,ran⟩,target,clear,space,exported⟩
    exact ⟨linked,⟨env,IndirectCell.initialized.mp ran⟩,target,clear,space,exported⟩
  · intro h
    obtain ⟨env,before,eq⟩ := h.cells
    refine ⟨h.linked,⟨env,?_,IndirectCell.initialized.mpr ⟨before,eq⟩⟩,
      h.target,h.noThen,h.namespaceObject,h.exported⟩
    rw [Flow.Linear.runs_iff,DynamicActiveComposition.capability_eq]
    rfl

theorem stable (h : Sent path x state) {k : ModuleLive.Location} (different : k ≠ key x.name) :
    state.cell k = (DynamicIndirect.start path state.base).cell k ∧
    state.calls.tasks.lookup 0 = some (.pending []) ∧
    state.calls.tasks.lookup 1 = some (.pending []) ∧
    state.cell (key x.name) = some (.promise 1) := by
  have sent := sent_iff.mp h
  obtain ⟨env,_,eq⟩ := sent.cells
  obtain ⟨_,a,b,c,_⟩ := sent.pending
  refine ⟨?_,a,b,c⟩
  rw [eq]
  exact other_cell different

def Sources (sys : System W Q R) (s : W) (strict : Bool) (root middle leaf : File) (q : Trial) :=
  Runs sys (GoalRead.readAs (Runtime.tokenize strict) DynamicIndirect.parse root.source) s q.caller s ∧
    (DynamicArgument.host root.name middle).valid middle.name = true ∧
    Modules.Parse.ascii q.caller.path = some middle.name ∧
    Runs sys (GoalRead.readAs Modules.tokenizeModule expression middle.source) s q.first.nested s ∧
    q.first.name = middle.name ∧ Modules.Parse.ascii q.first.nested = some leaf.name ∧
    leaf.name ≠ root.name ∧ Sent q.caller.path q.first q.state ∧
    NamespaceRead.Passive sys s middle.name leaf q.second ∧
    Runs machine (ModuleLiveComposition.read ⟨leaf.name,ModuleLive.namespaceKey⟩)
      q.second.slots (.value (.space leaf.name)) q.second.slots ∧
    ∃ d, NamespaceRead.Scalar q.second "default" d

theorem sources_iff : Sources sys s strict root middle leaf q ↔ Graph strict root middle leaf q := by
  rw [Sources,caller_iff,GoalRead.read_iff,and_iff_left rfl,sent_iff,
    NamespaceRead.passive_iff,ModuleLiveComposition.read_iff,and_iff_left rfl]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,⟨k,l⟩⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,NamespaceRead.scalar_iff.mp l⟩
  · intro h
    obtain ⟨k,l⟩ := h.actual
    exact ⟨h.scriptText,h.rootReady,h.rootSpecifier,h.defaultBody,h.name,
      h.nestedSpecifier,h.distinct,h.issued,h.second,h.namespaceObject,k,
      NamespaceRead.scalar_iff.mpr l⟩

end JsProof.JSCert.Registered.IndirectRead
