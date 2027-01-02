import FlowTypedCtorObjectGenerator
import FlowTypedCtorNewData

/-! Validate the returned identity, installed region and observable
access order. A truncation performed during number conversion empties
the original array without removing items already collected. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObjectComposition
open TypedCtorObject
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticGate.Id (typed)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect fetch sequence isolate isolate_iff)
open Flow (Runs)
open GeneratorMeta (V)
variable {p : TypedCtorObject.Program} {s : Source} {e : Element}
  {z : End TypedCtorObject.State} {a : Place} {h t : Memory} {i target : Nat} {v : V}
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed)
open DataViewFlow (Trace)
open Objects.Assign (lengthKey indexKey)
open Objects.SpeciesConstructor (ctorKey)
open TypedStaticGate.Id (customProto src)

def lengthZero (h : TypedFromEdit.Memory) : Code Unit Unit :=
  fetch (h.node src) fun o =>
  (expect (o.own lengthKey = some (Objects.Arrays.lengthDesc 0 true))).bind fun _ =>
  (expect (o.own (indexKey 0) = none)).bind fun _ =>
  (expect (o.own (indexKey 1) = none)).bind fun _ =>
  expect (o.own (indexKey 2) = none)

theorem lengthZero_iff {mem : TypedFromEdit.Memory} :
    Trace (lengthZero mem) () () () ↔ TypedFromTruncate.Emptied mem := by
  rw [lengthZero]
  cases hit : mem.node src with
  | none =>
    constructor
    · intro run;cases Flow.VM.execution_iff.mp run
    · rintro ⟨o,existsHere,_⟩
      cases hit.symm.trans existsHere
  | some obj =>
    rw [Flow.Linear.fetch,followed,expect_iff,followed,expect_iff,followed,expect_iff,expect_iff]
    constructor
    · exact fun ok => ⟨obj,hit,ok⟩
    · rintro ⟨o,seen,ok⟩
      cases hit.symm.trans seen
      exact ok

def checkedHeap (s : Source) (h : Memory) :=
  ∀ q, s = .cut q → q.truncate = 0 →
    Trace (lengthZero {(TypedFromTruncate.initial q) with nodes := h.nodes}) () () ()

theorem checkedHeap_iff : checkedHeap s h ↔ Clean s h :=
  ⟨fun ran q eq zero => lengthZero_iff.mp (ran q eq zero),
    fun ok q eq zero => lengthZero_iff.mpr (ok q eq zero)⟩

def audit (p : TypedCtorObject.Program) (z : End TypedCtorObject.State) (a : Place) :
    Code Unit Unit :=
  (expect (z.heap.extra.place = some a)).bind fun _ =>
  (expect (z.phase = .result)).bind fun _ =>
  (expect (z.status = .normal (.object a.target))).bind fun _ =>
  (expect (z.heap.extra.bad = false)).bind fun _ =>
  (expect (z.heap.extra.events.reverse = p.source.order)).bind fun _ =>
  (expect (z.heap.extra.raw = p.source.raw)).bind fun _ =>
  (expect (a.count = p.n)).bind fun _ =>
  (expect (p.source.raw.length = p.n)).bind fun _ =>
  (expect (p.n < 10)).bind fun _ =>
  (expect (a.target = (initial p.source).nodes.length)).bind fun _ =>
  (expect (a.block ≠ a.target)).bind fun _ =>
  (expect (z.heap.node a.target = some (Objects.ConstructorRealm.instanceObject customProto))).bind fun _ =>
  (expect (IteratorPlan.staticRead z.heap a.target ctorKey = some (.object typed))).bind fun _ =>
  (expect (IteratorPlan.staticRead z.heap typed Objects.ConstructorRealm.protoKey =
    some (.object customProto))).bind fun _ =>
  expect (Objects.Lineage.contains z.heap a.target customProto = some true)

theorem audit_iff : Trace (audit p z a) () () () ↔ z.heap.extra.place = some a ∧ Complete p z a := by
  rw [audit]
  repeat rw [followed,expect_iff]
  rw [expect_iff]

def Result (p : TypedCtorObject.Program) (z : End TypedCtorObject.State) (a : Place) :=
  Trace (audit p z a) () () () ∧ checkedHeap p.source z.heap

theorem result_iff : Result p z a ↔ TypedCtorObject.Result p z a := by
  rw [Result,audit_iff,checkedHeap_iff]
  constructor
  · rintro ⟨⟨installed,ok⟩,clean⟩
    exact ⟨installed,ok,clean,identity ok.2.2.2.2.2.2.2.2.2.2⟩
  · exact fun x => ⟨⟨x.installed,x.order⟩,x.emptied⟩

end JsProof.Test262.TypedCtorObjectComposition
