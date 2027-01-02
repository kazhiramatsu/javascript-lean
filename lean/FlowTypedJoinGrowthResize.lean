import FlowTypedJoinDetachInterleave
import FlowTypedResizeBlock
import FlowTypedStorageIndexed
import FlowTypedRangeLookup
import Test262TypedJoinGrowth

/-! Fixed and length-tracking inputs both read exactly the saved
number of elements. Each successful resize supplies the backing
storage to its own scan. Resource success is explicit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinGrowthComposition
open TypedJoinGrowth
open Objects.Resizable (Block)
open TypedJoinDetach (initial source changed)
open TypedJoinDetachComposition (primitive primitive_iff interleave interleave_iff execute_iff finished_iff)
open TypedStorage (Indexed indexed_iff)
open TypedRangeComposition (Linked member member_iff)
open TypedResizeComposition (adjust adjust_iff)
open TypedCtorNewComposition (expect expect_iff)
open Objects (Heap)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code effect machine)
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
open Values (Text)
open GeneratorMeta (V)
variable {S : Type} {a : Snapshot} {w : Witness} {e : Element} {f : Factory}
  {le : Bool} {mem : Bytes} {v : V} {out : Objects.Completion Text} {c : Case} {b : Block}

def Resized (c : Case) (e : Element) (b : Block) :=
  Trace (adjust 0 (c.shape.target*e.bytes) true) (c.shape.block e) true b

def readAfter (c : Case) (e : Element) (le : Bool) (_ : Bool) :=
  c.shape.post e le

def execute (c : Case) (e : Element) (le : Bool) :=
  let start := c.shape.block e
  interleave c.separator (c.shape.before e) (c.shape.post e le start) start
    (adjust 0 (c.shape.target*e.bytes) true) (readAfter c e le)

def Observed (c : Case) (e : Element) (le : Bool) (b : Block) :=
  let w := c.shape.before e
  let a := c.shape.post e le b
  Indexed a.record le b.data (c.shape.column (TypedArrayResize.format e).big) ∧
  Trace (expect (a.record.length = c.shape.region.length c.shape.target)) () () () ∧
  w.id = a.record.id ∧ w.view = a.record.view ∧
  Trace (execute c e le) initial (.normal c.expected) changed

theorem observed_iff (size : Resized c e b) :
    Observed c e le b ↔ Completed c e le b := by
  unfold Observed Completed
  dsimp only
  rw [indexed_iff,expect_iff,← finished_iff,TypedJoinDetachComposition.Finished,
    execute_iff,execute,interleave_iff size]
  exact Iff.rfl

def Conditions (c : Case) (e : Element) (le : Bool) :=
  Trace (expect c.shape.well) () () () ∧
  Linked "join" TypedJoin.method ⟨e,0,c.shape.region.count⟩ (c.shape.before e).capacity ∧
  ((c.shape.region.view e).offset % e.bytes = 0 ∧
    (c.shape.region.view e).Fits (c.shape.size*e.bytes)) ∧
  Trace (expect ((c.shape.before e).length = some c.shape.size)) () () () ∧
  initial.extra = 0 ∧
  Trace (primitive c.separator) initial (.normal (.primitive (.text c.separator))) changed ∧
  changed.extra = 1 ∧ (∃ b, Resized c e b) ∧
  ∀ b, Resized c e b → Observed c e le b

theorem run_iff :
    (Trace (member "join" TypedJoin.method e) () () () ∧ Conditions c e le) ↔ Runs c e le := by
  constructor
  · rintro ⟨get,well,link,align,original,start,cast,finish,⟨b,size⟩,all⟩
    refine ⟨expect_iff.mp well,member_iff.mp ⟨get,link⟩,align,expect_iff.mp original,
      start,primitive_iff.mp cast,finish,⟨b,adjust_iff.mp size⟩,?_⟩
    exact fun z resized =>
      (observed_iff (adjust_iff.mpr resized)).mp (all z (adjust_iff.mpr resized))
  · intro hit
    obtain ⟨get,link⟩ := member_iff.mpr hit.method
    obtain ⟨b,size⟩ := hit.changed
    exact ⟨get,expect_iff.mpr hit.admissible,link,hit.aligned,expect_iff.mpr hit.count,
      hit.start,primitive_iff.mpr hit.converted,hit.finish,⟨b,adjust_iff.mpr size⟩,
      fun z resized => (observed_iff resized).mpr (hit.precise z (adjust_iff.mp resized))⟩

end JsProof.Test262.TypedJoinGrowthComposition
