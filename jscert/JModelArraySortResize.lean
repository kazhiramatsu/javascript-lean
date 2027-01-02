import JModelArraySortRoute
import JModelAnnexAndTransfers
import FlowTypedArrayVisits
import Test262ArraySortResizeStage

/-!
Decode the very same command fragments and run them from the fixed,
zero-filled initial buffer. Constructor visits repeat even when elements
repeat. The logical packet at any program cut is independent of byte
order, even though the two concrete byte stores need not agree.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SortViews
open Test262
open Flow.Linear (Code isolate)
open Objects.TypedArrays (Element)
open Objects.DataViews (zeros)
open IteratorResize (extent)
open IteratorResizeEdit (transfer)
open TypedSortResize (Command full begin)
open ArraySortResize (grouped readPiece Complete Passed)
open DataViewFlow (Trace)
open TypedArrayFamily (Visits visits_iff)
variable {e : Element} {le derived : Bool} {p : TypedSortResize.Script}

def execute (p : TypedSortResize.Script) (derived : Bool) (e : Element) : Code Unit Unit :=
  let cmds := Flow.Series.compile (tick p.context e derived) p.commands
  (isolate (begin p.context) cmds).bind fun _ => .done ()

def Observed (p : TypedSortResize.Script) (le derived : Bool) (e : Element) :=
  (full.view e).offset % e.bytes = 0 ∧
  (full.view e).Fits (p.context.setup.initial * e.bytes) ∧
  ∃ w d, Route p.context e le derived (begin p.context)
    (extent e p.context.setup.initial zeros) p.commands w d

theorem observed_iff (room : p.context.setup.initial ≤ 8) :
    Observed p le derived e ↔ Complete p le e := by
  have initial := transfer (IteratorStable.empty_image e le room)
  exact and_congr Iff.rfl (and_congr Iff.rfl (route_iff initial))

theorem executes_one (ok : Observed p le derived e) :
    Trace (execute p derived e) () () () := by
  obtain ⟨_,_,_,_,path⟩ := ok
  unfold execute
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  exact ⟨_,_,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (trace path),rfl⟩,.done⟩

def Batch (p : TypedSortResize.Script) (le derived : Bool) (kinds : List Element) :=
  Trace (TypedArrayVisits.visit (execute p derived) kinds) () kinds () ∧
    Visits (Observed p le derived) kinds

theorem batch_iff {kinds : List Element} (room : p.context.setup.initial ≤ 8) :
    Batch p le derived kinds ↔ Visits (Complete p le) kinds := by
  rw [Batch,TypedArrayVisits.visit_iff,visits_iff,visits_iff]
  constructor
  · exact fun ok e mem => (observed_iff room).mp (ok.2 e mem)
  · intro run
    have all : ∀ e ∈ kinds, Observed p le derived e :=
      fun e mem => (observed_iff room).mpr (run e mem)
    exact ⟨⟨rfl,fun e mem => executes_one (all e mem)⟩,all⟩

structure Checked (p : TypedSortResize.Script) : Prop where
  setup : p.context.setup.Ready
  invoked : p.commands.any Command.invokes = true
  observed : p.commands.any Command.observes = true
  visits : ∀ le enabled derived, Batch p le derived (ForOf.Resize.constructors enabled)

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ok => ⟨ok.setup,ok.invoked,ok.observed,
    fun le enabled => (batch_iff ok.setup.size).mp (ok.visits le enabled false)⟩,
   fun ok => ⟨ok.setup,ok.invoked,ok.observed,
    fun le enabled _ => (batch_iff ok.setup.size).mpr (ok.loop le enabled)⟩⟩

theorem shared_cut (ok : Checked p) {enabled : Bool}
    (member : e ∈ ForOf.Resize.constructors enabled) (derived : Bool)
    {left right : List Command} (cut : p.commands = left ++ right) :
    ∃ packet, ∀ little, ∃ q w d,
      Route p.context e little derived (begin p.context)
        (extent e p.context.setup.initial zeros) left packet q ∧
      Route p.context e little derived packet q right w d := by
  have both : ∀ little, Observed p little derived e :=
    fun little => visits_iff.mp (ok.visits little enabled derived).2 _ member
  obtain ⟨_,_,_,_,ran⟩ := both false
  rw [cut] at ran
  obtain ⟨packet,_,head,_⟩ := split.mp ran
  refine ⟨packet,?_⟩
  intro little
  obtain ⟨_,_,w,d,ran⟩ := both little
  rw [cut] at ran
  obtain ⟨next,q,pre,post⟩ := split.mp ran
  cases unique head pre
  exact ⟨q,w,d,pre,post⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {s : W} {mode : Bool} {src : String} :
    ArraySortResize.Staged.Pass mode src ↔
      Files.groupedSource sys s readPiece grouped mode src Checked := by
  rw [Files.grouped_source_iff]
  exact ⟨fun ⟨h,b,is,p,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,p,eq,hdr,spelling,parse,checked_iff.mpr run⟩,
    fun ⟨h,b,is,p,eq,hdr,spelling,parse,run⟩ =>
      ⟨h,b,is,p,eq,hdr,spelling,parse,checked_iff.mp run⟩⟩

end JsProof.JSCert.Registered.SortViews
