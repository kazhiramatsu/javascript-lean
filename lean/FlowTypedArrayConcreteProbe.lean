import FlowIntrinsicVerifyFrozen
import FlowPropertiesSteps
import Test262TypedArrayConcrete

/-! Select the actual own descriptor before any writes. A configurable
field has the original trial, restoration and deletion. A frozen field
instead rejects both mutation attempts and retains its value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayConcreteComposition
open Objects (Calls Heap ObjectId Descriptor)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Field address projection holderNode holder_node)
open TypedArrayBrands (Node Store)
open TypedArrayInstances (Getter initial created)
open TypedArrayChecks (Target)
open TypedArrayConcrete (Throwing proto)
open Flow (Runs)
variable {site : Target} {expected : BuiltinProbe.Expectation} {field : Field}
  {kind other : Element} {fb : Calls Unit}
open PropertyComposition (Code Invocation seq seq_iff)
open Flow.ObjectEffect (inspect inspect_iff)
variable {sys : Flow.System (Heap Unit) Invocation Unit} {h t : Heap Unit}

def exercise (fb : Calls Unit) (site : Target) (field : Field) : Code Unit :=
  let trial := TypedArrayChecks.trial site.kind field
  match field.descriptor site.kind with
  | .data old false false false => IntrinsicProbe.frozen fb site.owner site.keyValue old trial
  | .data old writable false true =>
    PropertyComposition.probe fb site.owner site.keyValue old trial writable
  | _ => .blocked "unexpected concrete descriptor"

theorem exercise_iff :
    (∃ t, Runs sys (exercise fb site field) h () t) ↔ TypedArrayChecks.Probe fb h site field := by
  cases field with
  | width | prototype =>
    constructor
    · rintro ⟨_,done⟩; exact (IntrinsicProbe.frozen_iff.mp done).1
    · intro valid; exact ⟨h,IntrinsicProbe.frozen_iff.mpr ⟨valid,rfl⟩⟩
  | constructor | name | length => exact exists_congr fun _ => PropertyComposition.probe_iff

def confirm (site : Target) (e : BuiltinProbe.Expectation) (field : Field) : Code Unit :=
  inspect fun h =>
    decide (site.property = some field) &&
    decide ((h.node site.owner).bind (fun o => o.own site.keyValue) =
      some (field.descriptor site.kind)) &&
    BuiltinProbe.agrees e (field.descriptor site.kind)

theorem confirm_iff :
    Runs sys (confirm site expected field) site.heap () t ↔
    site.property = some field ∧ BuiltinProbe.Matches expected (field.descriptor site.kind) ∧
    (holderNode site.kind site.side site.key).own site.keyValue = some (field.descriptor site.kind) ∧
    site.heap = t := by
  rw [confirm,inspect_iff]
  have node : site.heap.node site.owner = some (holderNode site.kind site.side site.key) :=
    holder_node ..
  rw [node,Option.bind_some,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,BuiltinProbe.agrees_iff]
  exact ⟨fun ⟨⟨⟨found,own⟩,agree⟩,same⟩ => ⟨found,agree,own,same⟩,
    fun ⟨found,agree,own,same⟩ => ⟨⟨⟨found,own⟩,agree⟩,same⟩⟩

def exam (fb : Calls Unit) (site : Target) (e : BuiltinProbe.Expectation) (field : Field) :=
  seq (confirm site e field) (exercise fb site field)

def inactive : Calls Unit := fun _ _ _ h => (.typeError,h)
def expand : Flow.Expansion (Heap Unit) Invocation Unit :=
  fun _ => .blocked "descriptor checks do not call methods"

def Examined (site : Target) (e : BuiltinProbe.Expectation) (field : Field) :=
  ∀ fb, ∃ last, Flow.VM.Trace expand (Flow.VM.start (exam fb site e field) site.heap)
    (Flow.VM.start (.done ()) last)

theorem examined_iff :
    Examined site expected field ↔ TypedArrayChecks.Passed site expected field := by
  constructor
  · intro traces
    have each := fun fb => (exists_congr fun _ => Flow.VM.execution_iff).mp (traces fb)
    obtain ⟨_,run⟩ := each inactive
    obtain ⟨_,checked,_⟩ := seq_iff.mp run
    obtain ⟨selected,agreement,own,_⟩ := confirm_iff.mp checked
    refine ⟨selected,agreement,own,?_⟩
    intro call
    obtain ⟨_,run⟩ := each call
    obtain ⟨_,checked,trial⟩ := seq_iff.mp run
    cases (confirm_iff.mp checked).2.2.2
    exact exercise_iff.mp ⟨_,trial⟩
  · intro checks call
    obtain ⟨last,run⟩ := (exercise_iff (sys := Flow.plain expand)).mpr (checks.effects call)
    exact ⟨last,Flow.VM.execution_iff.mpr (seq_iff.mpr
      ⟨_,confirm_iff.mpr ⟨checks.selected,checks.agreement,checks.declared,rfl⟩,run⟩)⟩

end JsProof.Test262.TypedArrayConcreteComposition
