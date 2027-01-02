import FlowResizeAttemptPrepare

/-! The callback VM uses the same captured length as the validated
request. Compare both byte orders to the same result and event history. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open Flow.Linear.Pair (left right left_then right_then)
open DataViewFlow (Trace)
open TypedArrayResize (format)
variable {e : Element} {s t : Block} {le : Bool} {limit : Nat}

abbrev system := (typedProgram false false).system

def dispatch (q : Request) (e : Element) (le : Bool) (s t : Block) :
    Batch.Code TypedRABAttempt.State Request (Objects.Completion Objects.Value) :=
  let m := TypedRABAttempt.machine q
  (left (prepare q e s)).bind fun _ =>
    (right (Typed.walk q (current e le s t) m m.loop.begin 0 m.length)).bind fun result =>
      .read fun w => (left (finish q e t le w.2.heap.extra.output.reverse)).bind fun _ => .done result

def Dispatch (q : Request) (e : Element) (le : Bool) (s t : Block) (u : Trail TypedRABAttempt.State) :=
  Flow.VM.Trace system.expand
    (Flow.VM.start (dispatch q e le s t) ((),⟨TypedRABAttempt.before q,[]⟩))
    (Flow.VM.start (.done u.result) ((),⟨u.heap,u.events.reverse⟩))

theorem dispatch_iff : Dispatch q e le s t u ↔
    Trace (prepare q e s) () () () ∧
    Typed.Trace typed q (current e le s t) (TypedRABAttempt.machine q) (TypedRABAttempt.before q) u ∧
    Trace (finish q e t le u.heap.extra.output.reverse) () () () := by
  rw [Dispatch,Flow.VM.execution_iff,dispatch,Typed.Trace,Flow.VM.execution_iff]
  dsimp only
  change Runs system _ _ _ _ ↔ _
  rw [left_then]
  constructor
  · rintro ⟨⟨⟩,⟨⟩,init,rest⟩
    obtain ⟨reply,loop,run,read⟩ := right_then.mp rest
    obtain ⟨⟨⟩,⟨⟩,res,done⟩ := left_then.mp (Runs.read_iff.mp read)
    obtain ⟨rfl,eq⟩ := Runs.done_iff.mp done
    cases eq
    exact ⟨Flow.Linear.trace_iff.mpr init,run,Flow.Linear.trace_iff.mpr res⟩
  · rintro ⟨init,run,res⟩
    exact ⟨(),(),Flow.Linear.trace_iff.mp init,right_then.mpr ⟨_,_,run,.read
      (left_then.mpr ⟨(),(),Flow.Linear.trace_iff.mp res,.done⟩)⟩⟩

def Executed (q : Request) (e : Element) (limit : Nat) (s t : Block) (u : Trail TypedRABAttempt.State) :=
  Storage q e limit s t ∧ encoded e u.heap.extra.output.reverse ∧ ∀ le, Dispatch q e le s t u

theorem executed_iff (num : (format e).big = false) :
    Executed q e limit s t u ↔ TypedRABAttempt.Concrete q e limit s t u := by
  constructor
  · rintro ⟨store,enc,run⟩
    obtain ⟨setup,ran,post⟩ := dispatch_iff.mp (run false)
    have entry := prepare_iff.mp setup
    have walk := (Typed.trace_iff (supports store num)).mp ran
    have data := storage_iff.mp store
    exact ⟨entry.1,entry.2,walk,data,fun le _ mem => TypedRABAttempt.visited data num le walk mem,
      (finish_iff.mp ⟨post,enc⟩).1,fun le =>
      (finish_iff.mp ⟨(dispatch_iff.mp (run le)).2.2,enc⟩).2⟩
  · intro old
    have store := storage_iff.mpr old.physical
    exact ⟨store,(old.stored false).1,fun le => dispatch_iff.mpr
      ⟨prepare_iff.mpr ⟨old.entry,old.map⟩,(Typed.trace_iff (supports store num)).mpr old.traversal,
        (finish_iff.mpr ⟨old.filter,old.stored le⟩).1⟩⟩

end JsProof.Test262.ResizeAttempts
