import FlowTypedSetResizeObserve
import FlowTypedSetStoreHistory

/-! Keep helper duplicates, byte orders and the original staged source
certificate. The independently compiled calls share the same header. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetResizeComposition
open TypedSetResize
open Objects (Heap Key)
open Objects.Assign (indexKey lengthKey)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (Operation Frame Action Phase Status)
open IteratorResize (Region owner)
open Flow.Linear (Code effect machine expansion sequence require fetch store)
open DataViewFlow (Trace)
open Values (Datum Number)
open GeneratorMeta (V)
variable {r : Region} {e : Element} {le : Bool} {b t u : Block} {k : Key}
  {i n m j : Nat} {x : Datum} {v : V} {p : Call} {q f : Frame} {act : Action}
  {phase : Phase} {result : Status}
open TypedSetStoreComposition (assertResult assert_iff)
open TypedCtorNewComposition (expect expect_iff)
open IteratorFragments (Spells)
open ForOf.Resize (constructors)
variable {program : TypedSetResize.Program} {indexed enabled : Bool}

def prepare (indexed enabled : Bool) (p : Call) : Code Unit Unit :=
  let kinds := constructors enabled
  assertResult (TypedArrayVisits.visit (setup p indexed) kinds) kinds

theorem initialized_iff :
    Trace (prepare indexed enabled p) () () () ↔
      ∀ e ∈ constructors enabled, Trace (setup p indexed e) () () () := by
  unfold prepare
  dsimp only
  rw [assert_iff,TypedArrayVisits.visit_iff,and_iff_right rfl]

def Schedule (program : TypedSetResize.Program) (enabled : Bool) :=
  Trace (Flow.Series.compile (prepare program.indexed enabled) program.cases) () () () ∧
  ∀ c ∈ program.cases, ∀ e ∈ constructors enabled, ∀ le, Trial c e le

theorem schedule_iff : Schedule program enabled ↔
    ∀ c ∈ program.cases, ∀ le,
      TypedArrayFamily.Visits (Ran c program.indexed le) (constructors enabled) := by
  rw [Schedule,TypedArrayVisits.each]
  constructor
  · rintro ⟨ran,side⟩ c hit le
    exact TypedArrayFamily.visits_iff.mpr fun e m =>
      trial_iff.mp ⟨initialized_iff.mp (ran c hit) e m,side c hit e m le⟩
  · intro all
    have steps := fun c hit e m le =>
      trial_iff.mpr (TypedArrayFamily.visits_iff.mp (all c hit le) e m)
    exact ⟨fun c hit => initialized_iff.mpr fun e m => (steps c hit e m false).1,
      fun c hit e m le => (steps c hit e m le).2⟩

def Checked (program : TypedSetResize.Program) :=
  Trace (expect (program.cases.isEmpty = false)) () () () ∧ ∀ enabled, Schedule program enabled

theorem checked_iff : Checked program ↔ Passed program := by
  rw [Checked,expect_iff,Passed]
  constructor
  · rintro ⟨live,all⟩
    refine ⟨fun no => ?_,fun c hit le enabled => schedule_iff.mp (all enabled) c hit le⟩
    rw [no] at live; cases live
  · rintro ⟨live,all⟩
    refine ⟨?_,fun enabled => schedule_iff.mpr fun c hit le => all c hit le enabled⟩
    cases found : program.cases with
    | nil => exact False.elim (live found)
    | cons => rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ pre source items p, effective = script strict (pre ++ source) ∧
    headerOK pre = true ∧ Spells TypedSetResize.read true items source ∧
    grouped items = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetResize.Staged.Pass strict effective :=
  ⟨fun ⟨a,b,x,p,bind,header,spell,parse,ok⟩ =>
    ⟨a,b,x,p,bind,header,spell,parse,checked_iff.mp ok⟩,
    fun ⟨a,b,x,p,bind,header,spell,parse,ok⟩ =>
    ⟨a,b,x,p,bind,header,spell,parse,checked_iff.mpr ok⟩⟩

theorem passBoth {src pre source : String} (cert : TypedSetResize.Staged.Certificate source)
    (bind : src = pre ++ source) (comment : headerOK pre = true)
    (strict : Bool) : Pass strict (script strict src) :=
  pass_iff.mpr (TypedSetResize.Staged.passBoth cert bind comment strict)

end JsProof.Test262.TypedSetResizeComposition
