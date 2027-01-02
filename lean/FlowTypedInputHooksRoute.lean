import FlowTypedInputHooksInstall

/-! The source type selects the observation path. Buffer factories
can fail inside their helper before the caller sees a returned buffer.
The proof distinguishes that failure from the caller's constructor. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputHooksComposition
open TypedInputHooks
open TypedInputCells (Memory Event ops raised)
open TypedInputCellsComposition (assign assign_iff port models Image image_iff raised_iff)
open TypedStaticGate.Id (src arrayProto record)
open TypedInput (request)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.Assign (lengthKey indexKey)
open TypedArrayFamily (Factory Features Visits)
open Flow.Linear (Code machine effect fetch require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key num)
open TypedCtorNewComposition (nested nested_iff)
variable {p : TypedInputHooks.Program} {e : Element} {h t : Memory} {s : Shape}
  {out : End TypedInputCells.State} {f : Factory} {cb : Objects.Calls TypedInputCells.State}
open Flow.TypedSequence (Constructed construct_iff)
variable {stage : Stage}

def result (p : TypedInputHooks.Program) (s : Shape) (out : End TypedInputCells.State) :
    Code Unit Unit :=
  require (TypedInputHooks.Checked p s out) <|
    require (raised p.testError out = true) (.done ())

def Trial (p : TypedInputHooks.Program) (s : Shape) (e : Element) (h : Memory)
    (out : End TypedInputCells.State) :=
  let cb := call p.hooks s
  Trace (nested .int8 1) () () () ∧
  Trace (install cb (keys p.hooks)) (initial p s) () h ∧ Reads p s ∧
  Trace (array p) () (data p) () ∧
  Constructed (port p.big cb) (ops p.big cb) e request h out ∧
  Trace (result p s out) () () () ∧ Image (location p s) e out.heap.extra.raw [p.first]

theorem trial_iff : Trial p s e h out ↔ TypedInputHooks.Script p s e h out := by
  unfold Trial
  dsimp only
  rw [nested_iff,install_iff,reads_iff,array_iff,construct_iff (models _ _),
    result,Trace,Flow.VM.execution_iff,require_iff,require_iff,raised_iff,image_iff]
  exact ⟨fun ⟨created,set,arg,arr,run,⟨log,reason,_⟩,bytes⟩ =>
      ⟨created,set,arg,arr,run,fun _ other => other.unique run,log,reason,bytes⟩,
    fun ok => ⟨ok.sampleCreated,ok.ordinaryKeys,ok.argument,ok.source,ok.action,
      ⟨ok.trace,ok.reason,.done⟩,ok.image⟩⟩

def Routed (p : TypedInputHooks.Program) (e : Element) (f : Factory) (stage : Stage) :=
  ∃ s h out, route f = (s,stage) ∧ (stage = .helper → s = .array) ∧ Trial p s e h out

theorem routed_iff : Routed p e f stage ↔ TypedInputHooks.Attempt p e f stage := by
  constructor
  · rintro ⟨shape,h,out,same,helper,proof⟩
    cases stage with
    | caller => exact .caller same (trial_iff.mp proof)
    | helper =>
      have shapeEq := helper rfl
      cases shapeEq
      exact .helper same (trial_iff.mp proof)
  · intro ok
    cases ok with
    | caller same proof => exact ⟨_,_,_,same,(fun no => nomatch no),trial_iff.mpr proof⟩
    | helper same proof => exact ⟨_,_,_,same,fun _ => rfl,trial_iff.mpr proof⟩

theorem failed_inside (buffer : route f = (.array,.helper)) (ran : Routed p e f stage) :
    stage = .helper ∧ ∃ h out, Trial p .array e h out ∧ out.phase = .put ∧
      out.heap.extra.raw = [p.first] := by
  obtain ⟨site,h,out,proof,phase,raw⟩ := buffer_failed_inside buffer (routed_iff.mp ran)
  exact ⟨site,h,out,trial_iff.mpr proof,phase,raw⟩

end JsProof.Test262.TypedInputHooksComposition
