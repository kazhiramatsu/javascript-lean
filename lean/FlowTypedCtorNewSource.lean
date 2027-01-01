import FlowTypedCtorNewData
import FlowTypedArrayBrandAllocate
import Test262TypedCtorNewPrepare

/-! Trace the nested constructor and its two independent slot checks.
On the protected-copy path, actually close the donor and allocate on
that heap. The copy stays extensible while the donor stays closed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNewComposition
open TypedCtorNew
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open Values (Datum)
open Flow.Linear (Code machine expansion fetch require isolate isolate_iff)
open DataViewFlow (Trace)
open Flow (Runs)
open TypedArrayFactoryComposition (followed required)
variable {x : Source} {e src : Element} {le : Bool} {f : Factory}
  {cs : Column} {mem : Bytes} {post : Post} {a : Actual} {b : Buffer} {n : Nat}
open Objects.TypedArrays (validate)
open TypedArrayStates (targetId)
open TypedCtorProto (NewSource source)
open TypedArrayBrands (Store)
open TypedArrayBrandComposition (typed typed_eq)

def index (n : Nat) : Code Unit Unit :=
  expect ((Objects.DataViews.toIndex (.ofNat n)).toOption = some n)

theorem index_iff :
    Trace (index n) () () () ↔ Objects.DataViews.toIndex (.ofNat n) = .ok n := by
  rw [index,expect_iff]
  cases Objects.DataViews.toIndex (.ofNat n) <;> constructor <;> intro eq <;> cases eq <;> rfl

def nested (e : Element) (n : Nat) : Code Unit Unit :=
  let h : Store := {}
  (isolate h (typed e n)).bind fun pair =>
    require (validate pair.2.slots pair.2.load pair.1 =
      .normal ⟨(h.withBuffer e n).next,h.view e n,.live (n*e.bytes)⟩) <|
    expect ((source e n).length = some n)

theorem nested_iff : Trace (nested e n) () () () ↔ NewSource e n := by
  rw [nested]
  dsimp only
  rw [Trace,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,⟨⟩,built,next⟩
    have eq := Flow.Linear.runs_iff.mp (isolate_iff.mp built).1
    rw [typed_eq] at eq
    cases eq
    obtain ⟨valid,count⟩ := Flow.Linear.require_iff.mp next
    exact ⟨valid,expect_iff.mp (Flow.VM.execution_iff.mpr count)⟩
  · rintro ⟨valid,count⟩
    exact ⟨(_,_),(),isolate_iff.mpr ⟨Flow.Linear.runs_iff.mpr (typed_eq _ _ _),rfl⟩,
      Flow.Linear.require_iff.mpr ⟨valid,Flow.VM.execution_iff.mp (expect_iff.mpr count)⟩⟩

def copied (e src : Element) : Code Unit Unit :=
  fetch (Objects.TypedArrays.Construction.layout e (.copy (source src 0))) fun g =>
    expect (g.attach = none ∧ g.count = 0)

theorem copied_iff :
    Trace (copied e src) () () () ↔
      Objects.TypedArrays.Construction.Initialized e (.copy (source src 0)) ⟨none,0⟩ := by
  rw [copied,Trace,Flow.VM.execution_iff,Flow.Linear.fetch_runs,
    ← Objects.TypedArrays.Construction.initialized_iff]
  constructor
  · rintro ⟨⟨_,_⟩,layout,test⟩
    obtain ⟨rfl,rfl⟩ := expect_iff.mp (Flow.VM.execution_iff.mpr test)
    exact layout
  · intro ok
    exact ⟨_,ok,Flow.VM.execution_iff.mp (expect_iff.mpr ⟨rfl,rfl⟩)⟩

def extensible (h : World) (id : Nat) (b : Bool) : Code Unit Unit :=
  expect (Objects.Integrity.ordinary.extensible h id = some (.normal b,h))

def afterClose (src e : Element) : Code Unit Unit :=
  let prevent := Objects.TypedArrays.Extensibility.prevent (donor src) ⟨true,false⟩
  (isolate (view src) (.action prevent "missing donor")).bind fun result =>
    require (result = (.normal true,stopped src)) <|
    (isolate result.2 (Flow.Linear.emit (fun h => h.allocate (fresh e)))).bind fun pair =>
      require (pair.1 ≠ targetId) <|
        (extensible pair.2 pair.1 true).bind fun _ => extensible pair.2 targetId false

theorem afterClose_ok (src e : Element) : Trace (afterClose src e) () () () := by
  have facts := fresh_after_closed src e
  rw [afterClose]
  dsimp only
  rw [Trace,Flow.VM.execution_iff,Runs.bind_iff]
  refine ⟨(.normal true,stopped src),(),isolate_iff.mpr ⟨?_,rfl⟩,
    Flow.Linear.require_iff.mpr ⟨rfl,Runs.bind_iff.mpr
      ⟨(stopped src).allocate (fresh e),(),isolate_iff.mpr ⟨?_,rfl⟩,
        Flow.Linear.require_iff.mpr ⟨facts.1,Flow.VM.execution_iff.mp (followed.mpr
          ⟨expect_iff.mpr facts.2.1,expect_iff.mpr facts.2.2⟩)⟩⟩⟩⟩
  · rw [Flow.Linear.runs_iff,Flow.Linear.action]
    exact (closed src).1
  · exact Flow.Linear.runs_iff.mpr rfl

def acquire (e : Element) : Source → Code Unit Unit
  | .buffer b =>
    let size := b.size.eval e
    (index size).bind fun _ =>
      require (size % e.bytes = 0) (expect (size / e.bytes * e.bytes = size))
  | .record a b c => bag a b c
  | .list _ cells => array cells
  | .copy src protect =>
    (nested src 0).bind fun _ =>
    (copied e src).bind fun _ => if protect then afterClose src e else .done ()
  | .count _ | .empty => .done ()

theorem acquire_iff : Trace (acquire e x) () () () ↔ x.allocation e := by
  cases x with
  | empty | count => exact ⟨fun _ => trivial,fun _ => .refl⟩
  | buffer b =>
    rw [acquire]
    dsimp only
    rw [followed,index_iff,required,expect_iff]
    exact Iff.rfl
  | record => exact bag_iff
  | list => exact array_iff
  | copy src protect =>
    rw [acquire,followed,nested_iff,followed,copied_iff]
    constructor
    · rintro ⟨first,second,_⟩
      exact ⟨first,second,fun _ => ⟨(closed src).1,fresh_after_closed src e⟩⟩
    · rintro ⟨first,second,_⟩
      refine ⟨first,second,?_⟩
      cases protect
      · exact .refl
      · exact afterClose_ok _ _

end JsProof.Test262.TypedCtorNewComposition
