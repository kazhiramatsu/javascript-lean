import FlowResizeOffsetCycle

/-! Construct both receivers before the first edit. The second call
receives the actual block left by the tracking case. Both result
receivers use the species argument vector computed by the span. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeOffset
open TypedRABOffset (Want extent clipped restore)
open Objects.Resizable (Block resized)
open TypedArrayStates (bufferId targetId)
open TypedRABCallback (source home selected)
open TypedSpecies (resultId)
open TypedArrayBrands (number)
open TypedStorage (Returned returned_iff)
open TypedRABSpan (request)
open ResizeLength (Built built_iff)
open TypedSpeciesComposition (allocate allocate_iff)
open Flow.Linear (Code machine effect require require_iff isolate ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {p : TypedRABOffset.Program} {b : Block} {c : Option Nat} {q : Want}
open TypedResizeComposition (adjust)
open IteratorSearch (update)
open Objects.TypedArrays.Window (Span)
open ResizeLength (build)

def region (p : TypedRABOffset.Program) (c : Option Nat) :=
  build (p.shape c) .int8 p.capacity false bufferId targetId

def sub (p : TypedRABOffset.Program) (c : Option Nat) (span : Span) :=
  allocate 2 (span.arguments (p.gone c).view .subarray)
    {p.target c with id:=resultId} id (source (p.gone c))

theorem sub_run (ok : ResultView p c q) :
    Trace (sub p c (clipped c)) (home false)
      (.normal {p.target c with id:=resultId}) (selected false) := by
  rw [sub,ok.before.speciesArgs]
  exact ok.species

def call (p : TypedRABOffset.Program) (c : Option Nat) (q : Want) : Code Block Unit :=
  (adjust bufferId 0 true).bind fun ok => require (ok = true) <|
    (argument p c).bind fun receipt =>
      match receipt.1 with
      | .normal span =>
        (isolate (home false) (sub p c span)).bind fun out =>
          match out.1 with
          | .normal _ => check p c q
          | _ => .blocked "species construction failed"
      | _ => .blocked "valueOf failed"

theorem call_run (ok : Cycle p b c q) :
    Runs machine (call p c q) b () (restore p b) := by
  refine Runs.bind_iff.mpr ⟨true,resized bufferId b 0,Flow.VM.execution_iff.mp ok.shrink,
    require_iff.mpr ⟨rfl,?_⟩⟩
  refine Runs.bind_iff.mpr ⟨(.normal (clipped c),update IteratorSearch.start),restore p b,
    Flow.VM.execution_iff.mp ok.grow,?_⟩
  exact Runs.bind_iff.mpr ⟨(.normal {p.target c with id:=resultId},selected false),restore p b,
    Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (sub_run ok.result),rfl⟩,check_run ok⟩

def execute (p : TypedRABOffset.Program) : Code Block Unit :=
  ask (region p none) fun
    | .error _ => .blocked "tracking view"
    | .ok _ => ask (region p (some p.count)) fun
      | .error _ => .blocked "fixed view"
      | .ok _ => (call p none p.tracked).bind fun _ => call p (some p.count) p.fixed

theorem execute_trace (tracked : Cycle p p.initial none p.tracked)
    (fixed : Cycle p (restore p p.initial) (some p.count) p.fixed) :
    Trace (execute p) p.initial () (restore p (restore p p.initial)) := by
  refine Flow.VM.execution_iff.mpr (ask_iff.mpr ⟨_,tracked.result.receiver,?_⟩)
  refine ask_iff.mpr ⟨_,fixed.result.receiver,?_⟩
  exact Runs.bind_iff.mpr ⟨(),restore p p.initial,call_run tracked,call_run fixed⟩

end JsProof.Test262.ResizeOffset
