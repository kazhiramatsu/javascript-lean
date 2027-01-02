import Test262TypedViewLengthRun
import FlowTypedViewOpen

/-! A resize uses one resource bit. Assertions leave both the remaining
bits and the variable untouched. The raw execution checks the getter's
JavaScript number, the safety policy additionally compares the integer
before conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedViewLengthComposition
open TypedViewLength
open TypedArrayStates (Layout targetId bufferId)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block resized Resize)
open TypedArrayResize (Size)
open Flow.Linear (Code machine isolate isolate_iff require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedSetStoreComposition (assertResult assert_iff)
variable {e : Element} {p : TypedViewLength.Program} {l : Layout} {b t : Block}
  {x v : Option Nat} {ss tail : List Step} {bits rest : List Bool} {allow tight : Bool}
  {call : Objects.Calls Unit} {f : Field} {a y z : Option TypedViewLength.Formula} {req : Size} {n : Nat}
open TypedArrayBrands (number)
open Flow.Linear (fetch fetch_runs)

abbrev State := Block × Option Nat × List Bool

def observe (l : Layout) (tight : Bool) (call : Objects.Calls Unit)
    (f : Field) (a : Option TypedViewLength.Formula) : Code State Unit :=
  .read fun w =>
    fetch (assign l w.2.1 a) fun amount =>
      require (tight = true → amount = f.read l w.1.size)
        ((isolate (TypedArrayFamily.projection l.kind .prototype f.getter.key)
          (assertResult (TypedStorage.getter l (.live w.1.size) f.getter call)
            (.normal (number amount)))).bind fun _ => .done ())

theorem number_iff {size : Nat} :
    TypedStorage.Returned l (.live size) f.getter (number n) ↔ GetNumber l size f n :=
  TypedStorage.returned_iff

theorem observed {u : State} :
    Trace (observe l tight call f a) (b,x,bits) () u ↔
      (∃ amount, assign l x a = some amount ∧ (tight = true → amount = f.read l b.size) ∧
        GetNumber l b.size f amount) ∧ (b,x,bits) = u := by
  rw [Trace,Flow.VM.execution_iff,observe,Runs.read_iff,fetch_runs]
  constructor
  · rintro ⟨amount,assigned,ran⟩
    obtain ⟨policy,actual⟩ := require_iff.mp ran
    obtain ⟨⟨⟨⟩,heap⟩,_,access,finish⟩ := Runs.bind_iff.mp actual
    obtain ⟨returned,rfl⟩ := isolate_iff.mp access
    cases finish
    have value := Flow.Linear.trace_iff.mp
      (assert_iff.mp (Flow.VM.execution_iff.mpr returned))
    have fixed := getter l b.size f
    have same := Option.some.inj (value.symm.trans
      (Flow.Linear.trace_iff.mp (number_iff.mpr fixed call)))
    have eq : number amount = number (f.read l b.size) :=
      Objects.Completion.normal.inj (congrArg Prod.fst same)
    refine ⟨⟨amount,assigned,policy,number_iff.mp ?_⟩,rfl⟩
    rw [eq]
    exact number_iff.mpr fixed
  · rintro ⟨⟨amount,assigned,policy,get⟩,rfl⟩
    exact ⟨amount,assigned,require_iff.mpr ⟨policy,Runs.bind_iff.mpr
      ⟨((),_),_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp
        (assert_iff.mpr (number_iff.mpr get call)),rfl⟩,.done⟩⟩⟩

theorem invalidated (bad : (l.record (.live n)).outOfBounds = true) (f : Field) :
    f.read l n = 0 ∧ TypedStorage.Returned l (.live n) f.getter (number 0) :=
  ⟨(zero_at_bounds bad f).1,number_iff.mpr (zero_at_bounds bad f).2⟩

end JsProof.Test262.TypedViewLengthComposition
