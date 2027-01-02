import FlowTypedSetCoercePort
import FlowTypedCtorNewData
import FlowTypedStorageIndexed

/-! Check the logged calls in execution order and the actual contents
for each permitted byte image, including NaN choices. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCoerceComposition
open TypedSetCoerce
open TypedArrayFamily (Family Factory Features Visits)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedSetStore (Representative State)
open TypedSetStoreComposition (Built built_iff)
open TypedCtorNewComposition (expect expect_iff)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedTransfer (Execution execution_iff Models)
open GeneratorMeta (V)
open Values (Datum)
open DataViewFlow (Trace)
variable {h t : Mem} {f : Factory} {e : Element} {z : End (State TypedSetCoerce.Trace)}
  {p : TypedSetCoerce.Program}
open TypedSetStoreComposition (replay replay_iff assertResult assert_iff)
open TypedArrayFactoryComposition (build build_iff actual required)
open TypedStaticStore (record)
open TypedStorage (Indexed indexed_iff)
open Objects.DataViews (Admits)
open TypedFill (Initialized initialized_iff)

def Final (p : TypedSetCoerce.Program) (e : Element) (h : Mem) :=
  let w := record p.zeros.length e .passthrough
  ∀ le, ∃ log,
    Trace (replay w le p.zeros h.extra.edits) [] () log ∧
    Trace (expect (w.length = some p.expected.length)) () () () ∧
    ∀ pick, Admits pick log → Indexed w le (Objects.DataViews.replay pick log) p.expected

theorem final_iff : Final p e h ↔ p.Final e h := by
  constructor
  · intro all le
    obtain ⟨log,stores,size,read⟩ := all le
    exact ⟨log,replay_iff.mp stores,expect_iff.mp size,fun pick ok => indexed_iff.mp (read pick ok)⟩
  · intro all le
    obtain ⟨log,stores,size,read⟩ := all le
    exact ⟨log,replay_iff.mpr stores,expect_iff.mpr size,fun pick ok => indexed_iff.mpr (read pick ok)⟩

def finish (p : TypedSetCoerce.Program) (z : End (State TypedSetCoerce.Trace)) : Code Unit Unit :=
  require (z.phase = .result) <| require (z.status = .normal) <|
  require (z.heap.extra.data.reverse = methods 0 p.values) <|
  require (z.heap.extra.detached = false) <| expect (z.heap.node 0 = some p.source)

theorem finish_iff : Trace (finish p z) () () () ↔
    z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data.reverse = methods 0 p.values ∧
    z.heap.extra.detached = false ∧ z.heap.node 0 = some p.source := by
  rw [finish,required,required,required,required,expect_iff]

def setup (p : TypedSetCoerce.Program) (f : Factory) (e : Element) :=
  let q := TypedArraySetup.Request.direct p.values.length
  assertResult (build q e f) (actual q e f)

def Seen (p : TypedSetCoerce.Program) (f : Factory) (e : Element) :=
  Representative p.machine p.values.length e .passthrough ∧
  (∀ le, ∃ mem, Initialized p.present e f le mem ∧
    Indexed (p.present.record e f) le mem p.expected) ∧
  ∃ z, Execution (port p) context p.machine p.memory .start z ∧
    Trace (finish p z) () () () ∧
    Built p.zeros z.heap.extra.edits e .passthrough ∧ Final p e z.heap

theorem instance_iff : (Trace (setup p f e) () () () ∧ Seen p f e) ↔ Instance p f e := by
  unfold setup
  dsimp only
  rw [assert_iff,build_iff,and_iff_left rfl]
  constructor
  · rintro ⟨target,repr,compared,z,run,post,built,last⟩
    obtain ⟨atEnd,status,log,attached,source⟩ := finish_iff.mp post
    refine ⟨target,repr,fun le => ?_,z,(execution_iff (models p)).mp run,atEnd,status,log,
      attached,source,built_iff.mp built,final_iff.mp last⟩
    obtain ⟨mem,init,read⟩ := compared le
    exact ⟨mem,initialized_iff.mp init,indexed_iff.mp read⟩
  · intro ok
    obtain ⟨z,run,atEnd,status,log,attached,source,built,last⟩ := ok.called
    refine ⟨ok.target,ok.receiver,fun le => ?_,z,(execution_iff (models p)).mpr run,
      finish_iff.mpr ⟨atEnd,status,log,attached,source⟩,built_iff.mpr built,final_iff.mpr last⟩
    obtain ⟨mem,init,read⟩ := ok.compared le
    exact ⟨mem,initialized_iff.mpr init,indexed_iff.mpr read⟩

end JsProof.Test262.TypedSetCoerceComposition
