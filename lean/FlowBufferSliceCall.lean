import FlowBufferSliceArgs
import FlowLinearAsk

/-!
An ordinary slice requires the intrinsic constructor, a successful
byte-copy decision for the full requested width, and the assertion
on that very result. The destination and the argument log are kept
in the receipt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSliceComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSlice
open BufferSpeciesComposition (Memory Bytes transfer transfer_iff projected projected_iff)
open DataViewFlow (Trace)
variable {p : BufferSlice.Program} {h t u : Slice.Store} {bytes after : Bytes}
  {s strict : Bool} {n : Nat} {w : Window} {trial : Trial} {hit : Hit} {results : Record}
  {xs ys : List Trial} {log : List Hit}


def collect (s : Bool) (test : Expect) (w : Window) (events : Text) :
    Slice.Result → Code Memory Hit
  | .constructed ctor b (.ready count) =>
    Flow.Linear.require (ctor = 1 ∧ count = w.count ∧ BufferSlice.observe s b events test = true)
      (.done ⟨w,b,events⟩)
  | _ => .blocked "expected a completed intrinsic slice"

theorem collected {test : Expect} {events : Text} {result : Slice.Result} {a z : Memory} :
    Trace (collect s test w events result) a hit z ↔
      result = .constructed 1 hit.block (.ready w.count) ∧
      hit.window = w ∧ hit.log = events ∧ BufferSlice.observe s hit.block events test = true ∧ a = z := by
  rw [Trace,Flow.VM.execution_iff]
  cases result with
  | selectionError => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
  | constructed ctor b d =>
    cases d with
    | refuse => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1⟩
    | ready count =>
      rw [collect,require_iff]
      constructor
      · rintro ⟨⟨rfl,rfl,test⟩,done⟩
        cases done
        exact ⟨rfl,rfl,rfl,test,rfl⟩
      · obtain ⟨x,block,data⟩ := hit
        dsimp only
        rintro ⟨eq,rfl,rfl,test,rfl⟩
        cases eq
        exact ⟨⟨rfl,rfl,test⟩,.done⟩

def call (s : Bool) (n : Nat) (trial : Trial) : Code Memory Hit :=
  ask (prepare n trial.args) fun pair =>
    (transfer s n pair.1 .absent).bind (collect s trial.expected pair.1 pair.2)

def copyBytes (h : Hit) (d : Bytes) :=
  Slice.copy 0 h.block.data h.window.first h.window.count d

theorem call_iff : Trace (call s n trial) (h,bytes) hit (t,after) ↔
    Step s n trial h (hit,t) ∧ after = copyBytes hit bytes := by
  rw [Trace,Flow.VM.execution_iff,call,ask_iff]
  constructor
  · rintro ⟨⟨w,events⟩,args,last⟩
    obtain ⟨r,mid,run,seen⟩ := Flow.Runs.bind_iff.mp last
    obtain ⟨rfl,eq,log,observation,rfl⟩ := collected.mp (Flow.VM.execution_iff.mpr seen)
    obtain ⟨invoked,same⟩ := transfer_iff.mp (Flow.VM.execution_iff.mpr run)
    rw [Query.trace,prepare_eq] at args
    dsimp only at eq log
    subst w
    subst events
    exact ⟨⟨args,invoked,observation⟩,same⟩
  · rintro ⟨step,rfl⟩
    refine ⟨(hit.window,hit.log),?_,Flow.Runs.bind_iff.mpr ?_⟩
    · rw [Query.trace,prepare_eq]
      exact step.planned
    · exact ⟨_,_,Flow.VM.execution_iff.mp (transfer_iff.mpr ⟨step.selected,rfl⟩),
        Flow.VM.execution_iff.mp (collected.mpr ⟨rfl,rfl,rfl,step.checked,rfl⟩)⟩

theorem copied (done : Trace (call s n trial) (h,bytes) hit (t,after)) :
    Copied 0 hit.block.data hit.window.first hit.window.count bytes after := by
  obtain ⟨ok,rfl⟩ := call_iff.mp done
  exact ok.copyBytes bytes

end JsProof.Test262.BufferSliceComposition
