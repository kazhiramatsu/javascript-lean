import FlowResizeSetSourceIterate

/-! Evaluate next and inspect the actual result object. A truthy done
flag ends the loop without a value lookup. The two data descriptors
are read from the new heap through ordinary [[Get]]. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open Objects.Iteration
open Objects.IteratorResult (Created doneKey valueKey)
open IteratorResize (Level HeapState layout Answer)
open Flow.Linear (isolate isolate_iff)
open GeneratorMeta (V)
open StringScripts (getter)
variable {c : Level} {out : Answer} {v : V} {z : Int} {prior : HeapState}

def readField (id : Nat) (key : Objects.Key) : Code Level V :=
  .read fun c =>
    (isolate c.heap (TypedIntrinsic.read getter id key 1)).bind fun result =>
    match result.1 with
    | .normal v => .write {c with heap:=result.2} (.done v)
    | _ => .blocked "expected result data property"

theorem readField_ok {k : Objects.Key}
    (known : Objects.Get getter c.heap i k (.object i) 1 (.normal v,c.heap)) :
    Runs machine (readField i k) c v c := by
  rw [readField,Runs.read_iff,Runs.bind_iff]
  exact ⟨(.normal v,c.heap),c,isolate_iff.mpr ⟨TypedIntrinsic.read_iff.mpr known,rfl⟩,
    .write .done⟩

def inspect (id : Nat) : Code Level (Option V) :=
  (readField id doneKey).bind fun done =>
    match done with
    | .primitive (.flag true) => .done none
    | .primitive (.flag false) => (readField id valueKey).bind fun v => .done (some v)
    | _ => .blocked "expected Boolean done"

def advance (r : Region) (e : Element) (le : Bool) (b : Block) : Code Level (Option V) :=
  (next r e le b).bind fun reply =>
    match reply with
    | .normal id => inspect id
    | _ => .blocked "expected valid view"

theorem inspect_ok {done : Bool} (known : Created prior layout.object v done i c.heap) :
    Runs machine (inspect i) c (if done then none else some v) c := by
  obtain ⟨value,flag⟩ := known.reads getter
  rw [inspect,Runs.bind_iff]
  refine ⟨_,_,readField_ok flag,?_⟩
  cases done with
  | true => exact .done
  | false => exact Runs.bind_iff.mpr ⟨_,_,readField_ok value,.done⟩

theorem advance_run {done : Bool}
    (ran : Trace (next r e le b) c (.normal out.1) out.2)
    (known : Created prior layout.object v done out.1 out.2.heap) :
    Runs machine (advance r e le b) c (if done then none else some v) out.2 :=
  Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ran,inspect_ok known⟩

end JsProof.Test262.ResizeSetSource
