import FlowTypedSetResizeDrive
import FlowTypedResizeCompare
import Test262TypedSetResize

/-! Bind the result phase, proxy request count and observations to the
exact same backing block returned by the last frame. -/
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
open Objects.DataViews (Bytes zeros)
open IteratorResize (extent)
open TypedResizeComposition (snapshot snapshot_iff compareView compare_iff
  Initialized initialized_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedArrayFactoryComposition (followed required)
variable {h : Bytes} {indexed : Bool} {xs : Option (List Datum)} {fuel : Nat}

def view (r : Region) (e : Element) (le : Bool) (b : Block) :
    Option (List Datum) → Code Unit Unit
  | none => .done ()
  | some xs => require ((r.record e b).outOfBounds = false) (compareView r e le b xs)

theorem view_iff : Trace (view r e le b xs) () () () ↔ View r e le b xs := by
  cases xs with
  | none => exact ⟨fun _ => trivial,fun _ => .refl⟩
  | some => rw [view,required,compare_iff,View]

def fits (r : Region) (e : Element) (size : Nat) : Code Unit Unit :=
  let v := r.view e
  require (v.offset % e.bytes = 0) <| require (v.offset ≤ size) <| expect (v.endOffset size ≤ size)

theorem fits_iff : Trace (fits r e n) () () () ↔
    (r.view e).offset % e.bytes = 0 ∧ (r.view e).Fits n := by
  unfold fits
  dsimp only
  rw [required,required,expect_iff]
  exact Iff.rfl

def setup (p : Call) (indexed : Bool) (e : Element) : Code Unit Unit :=
  require (p.trigger.isSome = indexed) <| fits p.region e (4*e.bytes)

def finish (p : Call) (e : Element) (le : Bool) (b : Block) : Code Unit Unit :=
  (snapshot e le p.final b).bind fun _ =>
    (view p.region e le b p.view).bind fun _ =>
      (fits entire e b.size).bind fun _ =>
        compareView entire e le b p.whole

def test (p : Call) (e : Element) (le : Bool) (h : Bytes) (fuel : Nat) : Code Unit Block :=
  let b := extent e 4 h
  require ((p.region.record e b).length = some p.limit) <|
  require (p.range = p.rejected) <|
  (Flow.Linear.isolate ⟨b,0⟩ (drive p e le fuel .start)).bind fun out =>
    require (out.1 = (p.phase,p.status)) <|
    require (out.2.requested = p.steps) <|
      (finish p e le out.2.block).bind fun _ => .done out.2.block

theorem test_iff : Trace (test p e le h fuel) () t () ↔
    (p.region.record e (extent e 4 h)).length = some p.limit ∧ p.range = p.rejected ∧
    Bounded p e le fuel (extent e 4 h) 0 .start t p.steps p.phase p.status ∧
    Trace (finish p e le t) () () () := by
  unfold test
  dsimp only
  rw [required,required]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨result,⟨b,n⟩⟩,⟨⟩,ran,post⟩
    obtain ⟨eq,post⟩ := Flow.Linear.require_iff.mp post
    obtain ⟨count,post⟩ := Flow.Linear.require_iff.mp post
    change result = (p.phase,p.status) at eq
    change n = p.steps at count
    obtain ⟨⟨⟩,⟨⟩,done,tail⟩ := Flow.Runs.bind_iff.mp post
    subst result n
    cases tail
    exact ⟨Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp ran).1,
      Flow.VM.execution_iff.mpr done⟩
  · rintro ⟨ran,done⟩
    exact ⟨((p.phase,p.status),⟨t,p.steps⟩),(),
      Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,
      Flow.Linear.require_iff.mpr ⟨rfl,Flow.Linear.require_iff.mpr
        ⟨rfl,Flow.Runs.bind_iff.mpr ⟨(),(),Flow.VM.execution_iff.mp done,.done⟩⟩⟩⟩

def Trial (p : Call) (e : Element) (le : Bool) :=
  ∃ h fuel t, Initialized e le 4 4 zeros h ∧ Trace (test p e le h fuel) () t ()

theorem trial_iff : (Trace (setup p indexed e) () () () ∧ Trial p e le) ↔ Ran p indexed le e := by
  rw [setup,required,fits_iff]
  constructor
  · rintro ⟨⟨shape,allocation⟩,h,fuel,t,init,tested⟩
    obtain ⟨size,result,ran,post⟩ := test_iff.mp tested
    rw [finish,followed,followed,followed,snapshot_iff,view_iff,fits_iff,compare_iff] at post
    exact ⟨h,t,shape,initialized_iff.mp init,allocation,size,result,execution_iff.mp ⟨fuel,ran⟩,
      post.1,post.2.1,post.2.2.1,post.2.2.2⟩
  · rintro ⟨h,t,ok⟩
    obtain ⟨fuel,ran⟩ := execution_iff.mpr ok.execution
    refine ⟨⟨ok.shape,ok.allocated⟩,h,fuel,t,initialized_iff.mpr ok.initialized,
      test_iff.mpr ⟨ok.count,ok.outcome,ran,?_⟩⟩
    rw [finish,followed,followed,followed,snapshot_iff,view_iff,fits_iff,compare_iff]
    exact ⟨ok.final,ok.observed,ok.fresh,ok.compared⟩

end JsProof.Test262.TypedSetResizeComposition
