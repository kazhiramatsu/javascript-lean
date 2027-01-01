import FlowTypedSpeciesBuildCase
import FlowTypedCallbackBody
import FlowLinearPair
import Test262TypedSpeciesStart

/-! The constructor heap survives all callbacks. A separate callback
frame is initialized for one loop, then returned as a chronological
trail while the outer frame is restored. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedSpeciesComposition
open TypedSpecies
open Objects (Heap Object Key Descriptor)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (Arguments Produced)
open TypedArrayFamily (Factory Features Visits visits_iff)
open TypedArrayIndex (Prepared)
open Flow.Linear (machine expansion effect fetch require)
open GeneratorMeta (V)
variable {a : TypedSpecies.Input} {k : Element} {f : Factory} {le : Bool}
  {mem : Objects.DataViews.Bytes} {h t : Memory}
open Objects.ArrayCallback (Trail)
open TypedCallback (Log Call)

abbrev Loop := Flow.Callback.Profile.State Log
abbrev Task := Flow.Linear.Pair.Combined Memory Loop (Call × Flow.Callback.Profile.Call) Flow.Reply
abbrev World := Memory × Loop

def idle : Loop := ⟨TypedCallback.initial,[]⟩
def runner := Flow.Callback.Entry.machine (TypedCallbackComposition.respond false)
abbrev expand := Flow.Linear.Pair.expand (S := Memory) runner.expand
abbrev vm := Flow.plain expand

variable {u z : Loop} {A : Type}

def direct (x : Code A) : Task A := Flow.Linear.Pair.left x

theorem direct_iff {x : Code A} {v : A} :
    Flow.Runs vm (direct x) (h,u) v (t,z) ↔ Flow.Runs machine x h v t ∧ u = z := by
  rw [direct,Flow.Linear.Pair.left_iff,Flow.Linear.runs_iff]

def loop (a : TypedSpecies.Input) (k : Element) (f : Factory) (le : Bool)
    (mem : Objects.DataViews.Bytes) (c : Call) : Task (Trail Log) :=
  let q := TypedCallback.machine a.base false c
  .read fun prior => .write (prior.1,idle) <|
    (Flow.Linear.Pair.right (Flow.Callback.Typed.walk c
      (TypedCallbackComposition.read a.base k f le mem) q q.loop.begin 0 q.length)).bind fun answer =>
        .read fun current =>
          .write (current.1,prior.2) (.done ⟨answer,current.2.heap,current.2.log.reverse⟩)

theorem loop_iff {c : Call} {out : Trail Log} (ready : Prepared a.sample k f le mem) :
    Flow.Runs vm (loop a k f le mem c) (h,u) out (t,z) ↔
      (let q := TypedCallback.machine a.base false c
       Objects.TypedArrays.Callback.Traversal q TypedCallback.initial q.loop.begin 0 out) ∧
      h = t ∧ u = z := by
  dsimp only
  rw [← Flow.Callback.Typed.trace_iff
    (TypedCallbackComposition.supported (p := a.base) ready false c),
    Flow.Callback.Typed.Trace,Flow.VM.execution_iff,loop]
  dsimp only
  rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Linear.Pair.right_then]
  constructor
  · rintro ⟨status,s,walk,more⟩
    cases Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp more)
    dsimp only
    rw [List.reverse_reverse]
    exact ⟨walk,rfl,rfl⟩
  · rintro ⟨walk,rfl,rfl⟩
    refine ⟨_,_,walk,Flow.Runs.read_iff.mpr (Flow.Runs.write_iff.mpr ?_)⟩
    dsimp only
    rw [List.reverse_reverse]
    exact .done

end JsProof.Test262.TypedSpeciesComposition
