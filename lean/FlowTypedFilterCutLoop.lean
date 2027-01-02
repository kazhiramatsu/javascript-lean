import FlowTypedTransformSpecies
import FlowTypedAnswerFile
import Test262TypedFilterCut

/-! The first callback changes the backing store. The numeric read for
each subsequent event uses the modified snapshot, even for skipped values. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCutComposition
open TypedFilterCut
open TypedArrayStates (Layout targetId bufferId)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect require)
open DataViewFlow (Trace)
variable {c : TypedFilterCut.Case} {a b : Snapshot} {e : Element} {le : Bool}
  {f : Factory} {fixed : Bool} {mem : Bytes} {area : TypedFilterCut.Area}
  {p : TypedFilterCut.Program}
open Flow.Linear (insist continue_eq test)
open Objects.ArrayCallback (Event)
open TypedArrayFactoryComposition (required)
open TypedSetStoreComposition (assertResult assert_iff)

def invoke : Flow.Callback.Entry.Body TypedFilterCut.State TypedFilterCut.Case :=
  fun kind call => .read fun h =>
    let i := h.extra.count
    insist (decide (call = kind.args i)) <|
      .write {h with extra:={h.extra with count:=i+1, change:=if i = 0 then some kind else h.extra.change}}
          (.done (.normal (GeneratorMeta.flag (decide (i = 0 ∨ kind ≠ .first)))))

theorem invoke_eq (c : TypedFilterCut.Case) (arg : Objects.ArrayCallback.Invocation) (h : Objects.Heap TypedFilterCut.State) :
    effect (invoke c arg) h = c.invoke h arg := by
  rw [invoke,effect]
  dsimp only
  rw [test,TypedFilterCut.Case.invoke]
  apply continue_eq; intro; rfl

theorem supports (c : TypedFilterCut.Case) :
    Flow.Callback.Typed.Supports invoke c c.get c.plan :=
  ⟨fun _ _ _ => rfl,invoke_eq c⟩

def inspect (c : TypedFilterCut.Case) (a b : Snapshot) (ev : Event) : Code Unit Unit :=
  require (ev.index < c.count) <|
  require (ev = c.event ev.index) <|
    assertResult (TypedStorage.probe (if ev.index = 0 then a else b) ev.index) (c.cell ev.index)

def Scan (c : TypedFilterCut.Case) (a b : Snapshot) :=
  (a.record.id = targetId ∧ a.record.length = some c.count) ∧
  (b.record.id = a.record.id ∧ b.record.view = a.record.view) ∧
  Flow.Callback.Typed.Trace invoke c c.get c.plan initial c.last ∧
  c.last.heap.extra.change = some c ∧ c.last.heap.extra.count = c.count ∧
  c.last.heap.extra.kept = c.kept ∧
  Trace (Flow.Series.compile (inspect c a b) c.last.events) () () ()

theorem scan_iff : Scan c a b ↔ TypedFilterCut.Checked c a b := by
  have obs : Trace (Flow.Series.compile (inspect c a b) c.last.events) () () () ↔
      ∀ ev ∈ c.last.events, ev.index < c.count ∧ ev = c.event ev.index ∧
        TypedWith.fetches (if ev.index = 0 then a else b) ev.index (c.cell ev.index) := by
    rw [TypedArrayVisits.each]
    exact forall_congr' fun _ => forall_congr' fun _ =>
      by rw [inspect,required,required,assert_iff,TypedStorage.probe_iff]
  rw [Scan,Flow.Callback.Typed.trace_iff (supports _),obs]
  exact ⟨fun ⟨x,y,run,ch,n,k,reads⟩ => ⟨x,y,run,ch,n,k,reads⟩,
    fun r => ⟨r.original,r.preserved,r.execution,r.effect,r.count,r.collected,r.physical⟩⟩

end JsProof.Test262.TypedFilterCutComposition
