import FlowResizeCallbackCall
import FlowResizeCallbackOrdinary
import FlowCallbackBatch

/-! The borrowed Array profile and the typed profile use the same
constructor helper. Preserve all byte orders and every byte function
permitted by the initial four writes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeClosure
open IteratorResizeCallback
open IteratorResize (written extent)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element Witness)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open TypedArrayResize (format)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {e : Element} {le big derived : Bool} {before after : Block} {c : Case}
  {arg : Objects.ArrayCallback.Invocation} {z : Trail IteratorResizeCallback.State}
open ResizeIteration (allocate allocated_iff Roster roster_iff)
open TypedResizeComposition (Initialized initialized_iff)
open TypedArrayFamily (Visits)
open ForOf.Resize (constructors)
open Objects.DataViews (Bytes)

def ordinaryProgram (big : Bool) : Batch.Program Case IteratorResizeCallback.State Case where
  body := ordinary big
  start _ := initial
  call c := Entry.invoke c (c.ops big) c.request 4
  check := arrayChecks

def typedProgram (big : Bool) : Batch.Program Case TypedRABCallback.State Case where
  body := typed big
  start _ := TypedRABCallback.initial
  call c :=
    let q := TypedRABCallback.machine c big
    Typed.walk c (TypedRABCallback.read c big) q q.loop.begin 0 q.length
  check c := checks c big

theorem ordinary_accept : Batch.Accepted (ordinaryProgram big) c z ↔ Verified c big z :=
  array_iff

theorem typed_accept {out : Trail TypedRABCallback.State} :
    Batch.Accepted (typedProgram big) c out ↔ TypedRABCallback.Verified c big out :=
  typed_logical

def OrdinaryVisit (c : Case) (le : Bool) (e : Element) :=
  (∃ z, ArrayRun c (format e).big z) ∧ (∃ mem, Initialized e le 4 4 zeros mem) ∧
  (∀ mem, Initialized e le 4 4 zeros mem → ∃ after, Storage c e le (extent e 4 mem) after) ∧
  (c.handler.answer = .typedZero → ∀ derived cell,
    zeroOf e derived = some (c.handler.answer.value (format e).big cell))

theorem ordinary_visit :
    (DataViewFlow.Trace (allocate c.view.region e) () () () ∧ OrdinaryVisit c le e) ↔
      IteratorResizeCallback.Callback c le e := by
  rw [allocated_iff,OrdinaryVisit]
  constructor
  · rintro ⟨valid,⟨trail,ok⟩,⟨mem,start⟩,bytes,test⟩
    refine ⟨valid,⟨_,array_iff.mp ok⟩,⟨_,initialized_iff.mp start⟩,?_,test⟩
    intro x fill
    obtain ⟨_,store⟩ := bytes x (initialized_iff.mpr fill)
    exact ⟨_,storage_iff.mp store⟩
  · rintro ⟨valid,⟨trail,ok⟩,⟨mem,start⟩,bytes,test⟩
    refine ⟨valid,⟨_,array_iff.mpr ok⟩,⟨_,initialized_iff.mpr start⟩,?_,test⟩
    intro x fill
    obtain ⟨_,store⟩ := bytes x (initialized_iff.mp fill)
    exact ⟨_,storage_iff.mpr store⟩

def TypedVisit (c : Case) (le : Bool) (e : Element) :=
  (∃ z, Batch.Accepted (typedProgram (format e).big) c z) ∧
  (∃ mem, Initialized e le 4 4 zeros mem) ∧
  ∀ mem, Initialized e le 4 4 zeros mem →
    ∃ after z, ∀ derived, Executed c e le (extent e 4 mem) after derived z

theorem typed_visit :
    (DataViewFlow.Trace (allocate c.view.region e) () () () ∧ TypedVisit c le e) ↔
      TypedRABCallback.Callback c le e := by
  rw [allocated_iff,TypedVisit]
  constructor
  · rintro ⟨valid,⟨trail,ok⟩,⟨mem,start⟩,bytes⟩
    refine ⟨valid,⟨_,typed_accept.mp ok⟩,⟨_,initialized_iff.mp start⟩,?_⟩
    intro x fill
    obtain ⟨_,_,store⟩ := bytes x (initialized_iff.mpr fill)
    exact ⟨_,_,fun d => execution_iff.mp (store d)⟩
  · rintro ⟨valid,⟨trail,ok⟩,⟨mem,start⟩,bytes⟩
    refine ⟨valid,⟨_,typed_accept.mpr ok⟩,⟨_,initialized_iff.mpr start⟩,?_⟩
    intro x fill
    obtain ⟨_,_,store⟩ := bytes x (initialized_iff.mp fill)
    exact ⟨_,_,fun d => execution_iff.mpr (store d)⟩

end JsProof.Test262.ResizeClosure
