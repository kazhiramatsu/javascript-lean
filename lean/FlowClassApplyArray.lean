import FlowClassDescriptorDefine
import FlowClassLinearFallback
import FlowClassInspectThen
import FlowClassLinearScope
import FlowDescriptorsStatement

/-! Descriptor scripts retain the partial commit from a failed array
    shrink before interpreting the Boolean through Object or Reflect. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Descriptors.ApplyFlow
open Objects DescriptorScripts
open Objects.Properties (Fields Method)
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit effect_of_implements)
open Flow.Linear.Query (Reads)
open Flow.ObjectEffect (next)

abbrev Step := Flow.Linear.Code Store
abbrev Reply (A : Type) := Step (Objects.Completion A)

def resize (i : ObjectId) (o : Object) (old : Nat) (w : Bool) (d : Fields) : Reply Bool :=
  .read fun h => match d.value with
  | none => emit (fun s : Store => changed s i (Arrays.ordinary o d))
  | some (.symbol _) | some (.primitive (.big _)) => .done .typeError
  | some v =>
    let input := match v with
      | .primitive x => some x
      | .object j => convertObject h j
      | .symbol _ => none
    fetch input fun x =>
    fetch (ArrayScripts.primitiveNumber x) fun num =>
    match Arrays.fromNumber o old w d num with
    | none => emit fun s : Store => (rangeError s).map (fun _ => false)
    | some result => emit fun s : Store => changed s i result

theorem resize_effect (i o old w d h) :
    effect (resize i o old w d) h = changeArrayLength h i o old w d := by
  unfold resize changeArrayLength
  rw [effect]
  cases d.value with
  | none => rfl
  | some v =>
    have continueValue (input : Option Values.Datum) :
        effect (fetch input fun x =>
            fetch (ArrayScripts.primitiveNumber x) fun num =>
            match Arrays.fromNumber o old w d num with
            | none => emit fun s : Store => (rangeError s).map (fun _ => false)
            | some result => emit fun s : Store => changed s i result) h =
          (do
            let num ← ArrayScripts.primitiveNumber (← input)
            match Arrays.fromNumber o old w d num with
            | none => return (rangeError h).map (fun _ => false)
            | some result => return changed h i result) := by
      apply Reads.visit
      intro x
      apply Reads.visit
      intro num
      cases Arrays.fromNumber o old w d num <;> rfl
    cases v with
    | symbol => rfl
    | object j => exact continueValue (convertObject h j)
    | primitive x =>
      cases x with
      | big => rfl
      | _ => exact continueValue (some _)

def indexed (i : ObjectId) (k : Key) (d : Fields) : Reply Bool :=
  .read fun h =>
  fetch (h.node i) fun o =>
  fetch (Arrays.lengthOf o) fun nw =>
  if k = Assign.lengthKey then resize i o nw.1 nw.2 d else
    match Arrays.element o nw.1 nw.2 k d with
    | none => .done (.normal false)
    | some t => .write (h.setNode i t) (.done (.normal true))

theorem indexed_effect (i k d h) :
    effect (indexed i k d) h = defineArray h i k d := by
  rw [indexed,effect,defineArray]
  apply Reads.visit
  intro o
  apply Reads.visit
  rintro ⟨n,w⟩
  dsimp only
  by_cases same : k = Assign.lengthKey
  · rw [ite_eq_left same,ite_eq_left same]; exact resize_effect ..
  rw [ite_eq_right same,ite_eq_right same]
  cases Arrays.element o n w k d <;> rfl

end JsProof.Test262.Descriptors.ApplyFlow
