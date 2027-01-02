import FlowTypedAnswerTrace
import FlowTypedCallbackInit
import FlowTypedTransferDirect

/-! The setup trace binds the typed contents and the ordinary object
to the very same source, byte order and factory. Holds at the specified
memory even for an empty seed where no store can change the image. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerComposition
open TypedAnswer
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open ByteConversions (Column)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {t : Trial} {xs : Column} {out : Trail Nat} {a : Snapshot}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {b : TypedAnswer.Batch} {k : Family}
open TypedCtorNewComposition (acquire acquire_iff attach attach_iff)
open TypedFill (Initialized initialized_iff)
open TypedArrayFactoryComposition (required)
open TypedCtorNew (Made)
open DataViewFlow (Trace)
variable {x : TypedCtorNew.Source}

def Input (x : TypedCtorNew.Source) (e : Element) (f : Factory) (le : Bool) (mem : Bytes) :=
  Initialized (x.sample e) e f le mem ∧
    Trace (attach e ((x.sample e).snapshot e f le mem)) () () ()

theorem made_iff :
    (Trace (acquire e x) () () () ∧ Input x e f le mem) ↔ Made x e f le mem := by
  rw [acquire_iff,Input,initialized_iff,attach_iff rfl]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun old => ⟨old.setup,old.physical,old.ordinary⟩⟩

def start (e : Element) (b : TypedAnswer.Batch) : Code Unit Unit :=
  require (b.calls.isEmpty = false) (acquire e b.seed.source)

def Trials (k : Family) (f : Factory) (e : Element) (le : Bool) (b : TypedAnswer.Batch) :=
  ∃ mem, Input b.seed.source e f le mem ∧
    let s := b.seed.source.sample e
    Calls (s.request.layout e f) (s.request.capacity e) (b.seed.cells k)
      (s.snapshot e f le mem) b.calls

theorem trials_iff :
    (Trace (start e b) () () () ∧ Trials k f e le b) ↔ TypedAnswer.Done b k e f le := by
  rw [start,required]
  constructor
  · rintro ⟨⟨live,ran⟩,image,setup,events⟩
    exact ⟨live,image,made_iff.mp ⟨ran,setup⟩,calls_iff.mp events⟩
  · intro old
    obtain ⟨image,made,ran⟩ := old.source
    obtain ⟨setup,stored⟩ := made_iff.mpr made
    exact ⟨⟨old.present,setup⟩,image,stored,calls_iff.mpr ran⟩

theorem series_iff {bs : List TypedAnswer.Batch} :
    (Trace (Flow.Series.compile (start e) bs) () () () ∧ ∀ b ∈ bs, Trials k f e le b) ↔
    TypedSpan.Every (fun b => TypedAnswer.Done b k e f le) bs := by
  rw [TypedArrayVisits.each,each_iff]
  exact ⟨fun ⟨steps,checks⟩ b m => trials_iff.mp ⟨steps b m,checks b m⟩,
    fun all => ⟨fun b m => (trials_iff.mpr (all b m)).1,
      fun b m => (trials_iff.mpr (all b m)).2⟩⟩

end JsProof.Test262.TypedAnswerComposition
