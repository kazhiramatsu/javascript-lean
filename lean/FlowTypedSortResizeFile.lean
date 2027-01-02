import FlowTypedSortResizePath
import FlowTypedArrayVisits
import Test262TypedSortResizeStage

/-! Check the actual staged source. Both derived and base constructor
visits have a whole-program VM execution. The companion route retains
every physical transition and every permitted comparison schedule. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSortResizeComposition
open Flow.Linear (Code machine effect fetch require insist isolate sequence)
open Flow (Runs)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Values (Number Datum)
open TypedArrayResize (format)
open GeneratorMeta (V num)
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells atIndex concrete normalize)
open TypedSortResize
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {s t : Buffer} {r : Region} {b d : Block}
  {i n x : Nat} {v : V} {how : TypedSortResize.Order} {c : Context}
  {xs ys : List Nat} {caught twice : Bool}
open IteratorResizeEdit (transfer)
open Objects.DataViews (zeros)
open IteratorFragments (Spells)
open TypedArrayFamily (Visits visits_iff)
variable {p : TypedSortResize.Script} {derived : Bool}

def executeOne (p : TypedSortResize.Script) (derived : Bool) (e : Element) : Code Unit Unit :=
  (isolate (begin p.context) (execute p.context e derived p.commands)).bind fun _ => .done ()

def Detailed (p : TypedSortResize.Script) (le derived : Bool) (e : Element) :=
  (full.view e).offset % e.bytes = 0 ∧
  (full.view e).Fits (p.context.setup.initial * e.bytes) ∧
  ∃ w d, Route p.context e le derived (begin p.context)
    (extent e p.context.setup.initial zeros) p.commands w d

theorem detailed_iff (room : p.context.setup.initial ≤ 8) :
    Detailed p le derived e ↔ Complete p le e := by
  have image := transfer (IteratorStable.empty_image e le room)
  exact and_congr Iff.rfl (and_congr Iff.rfl (route_iff image))

theorem executes_one (ready : Detailed p le derived e) :
    Trace (executeOne p derived e) () () () := by
  obtain ⟨_,_,_,_,path⟩ := ready
  rw [executeOne,Trace,Flow.VM.execution_iff,Runs.bind_iff]
  exact ⟨_,_,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (trace path),rfl⟩,.done⟩

def Batch (p : TypedSortResize.Script) (le derived : Bool) (kinds : List Element) :=
  Trace (TypedArrayVisits.visit (executeOne p derived) kinds) () kinds () ∧
  Visits (Detailed p le derived) kinds

theorem batch_iff {kinds} (room : p.context.setup.initial ≤ 8) :
    Batch p le derived kinds ↔ Visits (Complete p le) kinds := by
  rw [Batch,TypedArrayVisits.visit_iff,visits_iff,visits_iff]
  constructor
  · exact fun ok e mem => (detailed_iff room).mp (ok.2 e mem)
  · intro ok
    have all : ∀ e ∈ kinds, Detailed p le derived e := fun e mem =>
      (detailed_iff room).mpr (ok e mem)
    exact ⟨⟨rfl,fun e mem => executes_one (all e mem)⟩,all⟩

structure Checked (p : TypedSortResize.Script) : Prop where
  setup : p.context.setup.Ready
  invoked : p.commands.any Command.invokes = true
  observed : p.commands.any Command.observes = true
  traces : ∀ le enabled derived, Batch p le derived (ForOf.Resize.constructors enabled)

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ok => ⟨ok.setup,ok.invoked,ok.observed,
    fun le enabled => (batch_iff ok.setup.size).mp (ok.traces le enabled false)⟩,
    fun ok => ⟨ok.setup,ok.invoked,ok.observed,
    fun le enabled _ => (batch_iff ok.setup.size).mpr (ok.loop le enabled)⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells readPiece true items source ∧
    grouped items = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSortResize.Staged.Pass strict effective :=
  ⟨fun ⟨h,s,items,p,b,c,l,r,ran⟩ => ⟨h,s,items,p,b,c,l,r,checked_iff.mp ran⟩,
    fun ⟨h,s,items,p,b,c,l,r,ran⟩ => ⟨h,s,items,p,b,c,l,r,checked_iff.mpr ran⟩⟩

theorem passBoth {src pre source : String} (cert : TypedSortResize.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedSortResize.Staged.passBoth cert bind comment strict)

end JsProof.Test262.TypedSortResizeComposition
