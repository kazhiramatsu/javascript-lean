import FlowClassRegExpSplitExpr
import FlowClassRegExpResultFields
import FlowLinearIsolate
import Test262RegExpSplitResult

/-! Define each result field in source order. A poisoned getter gets its
    own closure identity in the new heap. Its body is not run here. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpResult.ResultFlow (Build heap object_effect object_iff)
open RegExpIterator (functionPrototype)
open Flow.Linear (isolate isolate_eq isolate_iff)

def property : Cell → Build Descriptor
  | .poison => (heap.embed (allocate (proto functionPrototype))).bind fun fn =>
    .read fun x => .write (x.withHeap (markPoison fn x.heap))
      (.done (.accessor (some fn) none true true))
  | .data e => (heap.embed (value e)).bind fun v => .done (.fresh v)

theorem property_effect (a x) : effect (property a) x = field x a := by
  cases a with
  | poison => rfl
  | data e =>
    rw [property,sequence,heap.embedded,value_effect,field]
    dsimp only [heap]
    cases evaluate x.heap e <;> rfl

def record (fs : Fields) : Code ObjectId := .read fun h =>
  (isolate (RegExpResult.start h) (RegExpResult.ResultFlow.object property fs)).bind fun ix =>
    .write ix.2.heap (.done ix.1)

theorem record_iff {fs h i t} :
    Runs machine (record fs) h i t ↔
      ∃ y, RegExpResult.Literal field (RegExpResult.start h) fs i y ∧ y.heap = t := by
  rw [record,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨j,y⟩,_,inner,done⟩
    rw [Runs.write_iff] at done
    cases done
    exact ⟨y,(object_iff property_effect).mp (isolate_iff.mp inner).1,rfl⟩
  rintro ⟨y,lit,rfl⟩
  exact ⟨(i,y),h,isolate_iff.mpr ⟨(object_iff property_effect).mpr lit,rfl⟩,.write .done⟩

theorem record_effect (fs h) : effect (record fs) h =
    (RegExpResult.literal field (RegExpResult.start h) fs).map fun iy => (iy.1,iy.2.heap) := by
  rw [record,effect,sequence,isolate_eq,object_effect property_effect]
  cases RegExpResult.literal field (RegExpResult.start h) fs <;> rfl

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
