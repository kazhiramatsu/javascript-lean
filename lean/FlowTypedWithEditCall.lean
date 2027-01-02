import FlowTypedReplacementHooks
import FlowTypedSetStorePort
import FlowTypedAnswerBatch
import Test262TypedWithEdit

/-! Changing the source element is an observable part of valueOf.
The conversion performs the ordinary method lookup and receiver check
before this write, and returns the replacement only after it succeeds. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithEditComposition
open TypedWithEdit
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code effect require)
open GeneratorMeta (V)
open DataViewFlow (Trace)
variable {p : TypedWithEdit.Program} {e : Element} {f : Factory} {le : Bool}
  {k : Nat} {prior log : Objects.DataViews.History}
open TypedIntrinsic (dispatch dispatches)
open TypedSetGate (isBig)
open TypedPrimitiveComposition (after after_effect)
open TypedArrayStates (targetId)
abbrev Mem := TypedSetStore.Memory Unit

def update (p : TypedWithEdit.Program) :=
  TypedSetStoreComposition.put (dispatch prim.call) prim (isBig p.family) targetId p.write
    (.primitive p.stored)

theorem update_effect (p : TypedWithEdit.Program) (h : Mem) :
    effect (update p) h = write p h :=
  TypedSetStoreComposition.put_effect (a:=prim) (dispatches prim.call) _ _ _ _ _

def hook (p : TypedWithEdit.Program) (fn self : V) (args : List V) :
    Code Mem (Objects.Completion V) :=
  require (fn = .object 2 ∧ self = .object 1 ∧ args = []) <|
    after (update p) fun _ => .done (.normal (.primitive p.replacement))

theorem hook_effect (p : TypedWithEdit.Program) (fn self : V) (args : List V) (h : Mem) :
    effect (hook p fn self args) h = (coerce p).call h fn self args := by
  rw [hook,Flow.Linear.require_eq]
  dsimp only [coerce]
  apply Flow.Linear.continue_eq
  intro
  exact after_effect (update_effect _ _) (fun _ _ => rfl)

def casts (p : TypedWithEdit.Program) : Flow.Coercion.Methods (TypedSetStore.State Unit) Empty Empty :=
  { TypedTransferPlans.methods (dispatch prim.call) (fun v => decide (v = .object 2))
    with call := hook p }

theorem models (p : TypedWithEdit.Program) :
    Flow.Coercion.Models Flow.Linear.machine (casts p) (coerce p) := by
  refine ⟨(TypedTransferPlans.methods_ok (dispatches prim.call)
    (fun v => decide (v = .object 2))).get,fun _ _ => rfl,?_⟩
  intro fn self args h out t
  rw [casts,Flow.Linear.runs_iff]
  exact (congrArg (· = some (out,t)) (hook_effect p fn self args h)).to_iff

def size (p : TypedWithEdit.Program) (h : Mem) :=
  if h.extra.detached then none else some p.initial.length

def choose (p : TypedWithEdit.Program) :=
  Flow.TypedRanges.replacement (TypedReplacementComposition.port (size p) (casts p) (isBig p.family))
    (.primitive p.index) (.object 1)

def Selection (p : TypedWithEdit.Program) (k : Nat) :=
  Trace (choose p) TypedWithEdit.start (.normal (.copy p.initial.length k p.replacement)) p.post ∧
    ∀ e ∈ p.family.elements true, TypedColumn.normalize e (copied p k) = some p.result

theorem selection_iff : Selection p k ↔ Selected p k :=
  have actual := TypedReplacementComposition.models (models p) (size p) (isBig p.family)
  ⟨fun ⟨run,result⟩ => ⟨(Flow.TypedRanges.replacement_iff actual).mp run,result⟩,
    fun old => ⟨(Flow.TypedRanges.replacement_iff actual).mpr old.converted,old.output⟩⟩

end JsProof.Test262.TypedWithEditComposition
