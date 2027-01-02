import FlowTypedSetSlotsGetter
import FlowTypedSetStoreBuilds
import FlowTypedSetStorePort
import Test262TypedSetSlots

/-! The array-like path goes through property access and element
conversion. The two views in a typed source go through internal slots. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlotsComposition
open TypedSetSlots
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (rawOps remote End)
open Objects.DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open ByteConversions (Column atIndex)
variable {h t : Bytes} {a b : Witness} {i j n m : Nat} {v : V} {le : Bool}
  {xs ys : Column} {f : Factory} {e : Element} {p : TypedSetSlots.Program}
open TypedStaticStore (record)
open TypedSetCopy (fresh merge slots load Pair)
open Flow.TypedTransfer (standard standard_models Models Execution execution_iff)
open TypedSetStore (Representative State image)
open TypedSetStoreComposition (Built built_iff assertResult assert_iff)
open TypedSetGateComposition (Linked linked_iff)
open TypedIntrinsic (dispatch dispatches)
open TypedArrayFactoryComposition (build actual build_iff)
open TypedCtorNewComposition (expect expect_iff)

def arrayPort (p : TypedSetSlots.Program) :=
  let a := hooks p.answer
  TypedSetStoreComposition.port (dispatch a.call) a p.k

theorem array_models (p : TypedSetSlots.Program) : Models (arrayPort p) p.ops :=
  TypedSetStoreComposition.models (a := hooks p.answer) (dispatches _) p.k 2

def finish (p : TypedSetSlots.Program) (z : End (State Nat)) : Code Unit Unit :=
  expect (z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.data = 0 ∧
    z.heap.extra.detached = false ∧ image (zeroes p.k) z.heap.extra.edits = p.values)

def Copied (p : TypedSetSlots.Program) (e : Element) (f : Factory) :=
  Representative p.ops 2 e f ∧
  ∃ z, Execution (arrayPort p) p.ctx p.ops p.heap .start z ∧
    Trace (finish p z) () () () ∧ Built (zeroes p.k) z.heap.extra.edits e f

theorem copied_iff : Copied p e f ↔ Ordinary p e f := by
  constructor
  · rintro ⟨repr,z,run,post,stores⟩
    obtain ⟨atEnd,status,count,attached,values⟩ := expect_iff.mp post
    exact ⟨repr,z,(execution_iff (array_models p)).mp run,atEnd,status,count,attached,values,
      built_iff.mp stores⟩
  · intro ok
    obtain ⟨z,run,atEnd,status,count,attached,values,stores⟩ := ok.actual
    exact ⟨ok.receiver,z,(execution_iff (array_models p)).mpr run,
      expect_iff.mpr ⟨atEnd,status,count,attached,values⟩,built_iff.mpr stores⟩

def setup (f : Factory) (e : Element) : Code Unit Unit :=
  assertResult (build (.via 2) e f) (actual (.via 2) e f)

def Seen (p : TypedSetSlots.Program) (f : Factory) (e : Element) :=
  Installed e p.byte p.answer ∧
  (p.byte = true → p.onSource = true → Installed (other e) p.byte p.answer) ∧
  (∀ cap, Linked (TypedStaticStore.layout 2 e f) cap) ∧
  (p.typed = false → Copied p e f) ∧
  (p.typed = true → Copies p e f)

theorem visit_iff : (Trace (setup f e) () () () ∧ Seen p f e) ↔ Visit p e f := by
  rw [setup,assert_iff,build_iff,and_iff_left rfl,Seen,installed_iff]
  constructor
  · rintro ⟨ready,inst,secondary,method,plain,typed⟩
    exact ⟨inst,fun a b => installed_iff.mp (secondary a b),ready,
      fun cap => linked_iff.mp (method cap),fun h => copied_iff.mp (plain h),
      fun h => copies_iff.mp (typed h)⟩
  · intro ok
    exact ⟨ok.receiver,ok.installation,fun a b => installed_iff.mpr (ok.secondary a b),
      fun cap => linked_iff.mpr (ok.method cap),fun h => copied_iff.mpr (ok.plain h),
      fun h => copies_iff.mpr (ok.source h)⟩

end JsProof.Test262.TypedSetSlotsComposition
