import FlowTypedInputCellsImage
import FlowTypedCtorNewSource
import Test262TypedInputHooks

/-! The hook properties use ordinary keys. Build and mutate the
sample object in order, then read the argument fields through ordinary
lookup for every callback, including the array-like case. -/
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
abbrev Pair := Objects.Key × Nat
variable {ks : List Pair}

def install (cb : Objects.Calls TypedInputCells.State) : List Pair → Code Memory Unit
  | [] => .done ()
  | (k,id)::tail =>
    require (TypedArrayIndex.route k = some .ordinary) <|
      (assign cb record k (.object id) sample).bind fun _ => install cb tail

theorem install_iff : Trace (install cb ks) h () t ↔ Installed cb h ks t := by
  induction ks generalizing h with
  | nil =>
    exact ⟨fun ran => by cases Flow.VM.execution_iff.mp ran; exact .nil,
      fun ok => by cases ok; exact .refl⟩
  | cons item tail ih =>
    obtain ⟨k,id⟩ := item
    rw [install,Trace,Flow.VM.execution_iff,require_iff,TypedArrayIndex.classified_iff,Runs.bind_iff]
    constructor
    · rintro ⟨ordinary,⟨⟩,u,head,rest⟩
      exact .cons ordinary (assign_iff.mp (Flow.VM.execution_iff.mpr head))
        (ih.mp (Flow.VM.execution_iff.mpr rest))
    · intro ok
      cases ok with
      | cons ordinary head rest =>
        exact ⟨ordinary,(),_,Flow.VM.execution_iff.mp (assign_iff.mpr head),
          Flow.VM.execution_iff.mp (ih.mpr rest)⟩

def Reads (p : TypedInputHooks.Program) (s : Shape) :=
  let i := if s = .like then src else primary s
  let h := initial p s
  ∀ fn : Objects.Calls TypedInputCells.State,
    TypedIntrinsic.Read fn h i lengthKey h.nodes.length (.normal (num 2)) h ∧
    TypedIntrinsic.Read fn h i (indexKey 0) h.nodes.length (.normal (.primitive p.first)) h ∧
    TypedIntrinsic.Read fn h i (indexKey 1) h.nodes.length (.normal sample) h

theorem reads_iff : Reads p s ↔ Provided p s :=
  forall_congr' fun _ => and_congr TypedIntrinsic.trace_iff
    (and_congr TypedIntrinsic.trace_iff TypedIntrinsic.trace_iff)

def array (p : TypedInputHooks.Program) : Code Unit Objects.Object :=
  fetch (Objects.Arrays.literal (some arrayProto) [some (.primitive p.first),some sample])
    fun obj => .done obj

theorem array_iff : Trace (array p) () (data p) () ↔
    Objects.Arrays.literal (some arrayProto) [some (.primitive p.first),some sample] = some (data p) := by
  rw [array,Trace,Flow.Linear.trace_iff]
  cases Objects.Arrays.literal (some arrayProto) [some (.primitive p.first),some sample] with
  | none => exact ⟨(fun no => nomatch no),fun no => nomatch no⟩
  | some obj =>
    change some (obj,()) = some (data p,()) ↔ _
    constructor <;> intro ok <;> cases ok <;> rfl

end JsProof.Test262.TypedInputHooksComposition
