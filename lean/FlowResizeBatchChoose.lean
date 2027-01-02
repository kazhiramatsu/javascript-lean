import FlowResizeBatchMotion
import FlowTypedRangeHooks

/-! Capture the receiver's length for relative-index conversion.
No typed byte copy runs unless the resulting range is still live. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBatch
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory)
open TypedRABBatch (Update Motion)
open ForOf.Resize (scalar conversion)
open Flow.Linear (isolate isolate_iff require require_iff)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
  {n i x : Nat} {caught : Bool} {motion : Motion} {a : Update}
open TypedRABBatch (Captured reverseSteps makeCopy makeFill fillSteps)
open TypedRangeComposition (step step_iff dispatch callable dispatches)
open Objects.TypedArrays.Ranges (Request Plan live)
open TypedRange (start)

def prepare (e : Element) (dim : Option Nat) (q : Request) :=
  step (fun _ => dim) dispatch callable (format e).big q

def CapturedPlan (r : Region) (e : Element) (b : Block) (q : Request) (p : Plan) :=
  ∃ t, Trace (prepare e (r.record e b).length q) start (.normal p) t

theorem capture_iff {q : Request} {p : Plan} :
    CapturedPlan r e b q p ↔ Captured r e b q p :=
  exists_congr fun _ => step_iff dispatches _ callable _

def Planned (r : Region) (e : Element) (b : Block) (n : Nat) : Job → Motion → Prop
  | .reverse,m => m = .values (reverseSteps n)
  | .copy i j k,m => ∃ c, CapturedPlan r e b (makeCopy i j k) (.copyWithin c n) ∧
      live c n = c.count ∧ m = .bytes c
  | .fill x args,m => ∃ a z, CapturedPlan r e b (makeFill (format e).big x args)
      (.fill (scalar e x) a z) ∧ m = .values (fillSteps a z x)

theorem planned_iff :
    Planned r e b n j motion ↔ TypedRABBatch.Planned r e b n j motion := by
  constructor
  · intro ok
    cases j with
    | reverse => cases ok; exact .reverse
    | copy =>
      obtain ⟨_,chosen,all,rfl⟩ := ok
      exact .copy (capture_iff.mp chosen) all
    | fill =>
      obtain ⟨_,_,chosen,rfl⟩ := ok
      exact .fill (capture_iff.mp chosen)
  · intro ok
    cases ok with
    | reverse => exact rfl
    | copy chosen all => exact ⟨_,capture_iff.mpr chosen,all,rfl⟩
    | fill chosen => exact ⟨_,_,capture_iff.mpr chosen,rfl⟩

def choose (e : Element) (n : Nat) : Job → Code Buffer Motion
  | .reverse => .done (.values (reverseSteps n))
  | .copy i j k =>
    (isolate start (prepare e (some n) (makeCopy i j k))).bind fun pair =>
      match pair.1 with
      | .normal (.copyWithin c len) => require (len = n ∧ live c n = c.count) (.done (.bytes c))
      | _ => .blocked "expected a byte plan"
  | .fill x args =>
    (isolate start (prepare e (some n) (makeFill (format e).big x args))).bind fun pair =>
      match pair.1 with
      | .normal (.fill v a z) => require (v = scalar e x) (.done (.values (fillSteps a z x)))
      | _ => .blocked "expected a fill plan"

theorem choose_run (len : (r.record e b).length = some n) (ok : Planned r e b n j motion) :
    Runs machine (choose e n j) s motion s := by
  cases j with
  | reverse => cases ok; exact .done
  | copy =>
    obtain ⟨_,⟨_,run⟩,full,rfl⟩ := ok
    rw [len] at run
    exact Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp run,rfl⟩,
      require_iff.mpr ⟨⟨rfl,full⟩,.done⟩⟩
  | fill =>
    obtain ⟨_,_,⟨_,run⟩,rfl⟩ := ok
    rw [len] at run
    exact Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp run,rfl⟩,
      require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.ResizeBatch
