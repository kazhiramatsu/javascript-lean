import Test262TypedFilterOrderLoop
import Test262TypedSpeciesDefaultCreate

/-!
Perform the original constructor write and getter installation. Record the callback counter at the exact point of Get. Undefined from either getter selects the default intrinsic.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)



open TypedArrays.Callback.Count (Job Counter)
open TypedCallbackCount (source)
open TypedSpecies (resultId)

open TypedSpecies (Edit Site Changed applyEdit changed)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpeciesDefault (fresh expose fresh_length)
open SpeciesConstructor (Selected)

def box : Edit := .write .own (.object 3)
def edit (symbol : Bool) : Edit := .getter (if symbol then .species else .own) false
def boxed := (applyEdit TypedSpecies.initial box).getD TypedSpecies.initial
def placed (symbol : Bool) := (applyEdit boxed (edit symbol)).getD boxed

theorem setup (symbol : Bool) : Changed TypedSpecies.initial box boxed ∧
    Changed boxed (edit symbol) (placed symbol) := by
  cases symbol <;> exact ⟨changed rfl,changed rfl⟩

def same (i n : Nat) := (Number.ofNat i).strictEqual (Number.ofNat n)

theorem recognized {i n : Nat} (iSmall : i ≤ 2^53) (nSmall : n ≤ 2^53) :
    same i n = true ↔ i = n := by
  have eq := Number.strict_int_iff (a:=Int.ofNat i) (b:=Int.ofNat n) iSmall nSmall
  exact eq.trans ⟨Int.ofNat.inj,congrArg Int.ofNat⟩

structure Meter where
  count : Nat
  before : Bool := false
  observed : Option (V × List V × Nat) := none

def entered (symbol : Bool) (count : Nat) : Heap Meter :=
  ⟨(placed symbol).nodes,{count}⟩

def returned (symbol : Bool) (count n : Nat) : Heap Meter :=
  ⟨(placed symbol).nodes,{count,before:=same count n,observed:=some (.object (if symbol then 3 else 0),[],count)}⟩

def getter (n : Nat) : Calls Meter := fun id receiver args h =>
  if id = 4 then
    let seen := h.extra.count
    (.normal .undef,{h with extra:={count:=seen,before:=same seen n,observed:=some (receiver,args,seen)}})
  else (.typeError,h)

def choice (n : Nat) : SpeciesConstructor.Ops Meter :=
  ⟨2,2,getter n,4,fun _ i => decide (i = 2)⟩

theorem selected (symbol : Bool) (count n : Nat) :
    Selected (choice n) (entered symbol count) 0 (.normal 2,returned symbol count n) := by
  cases symbol <;> exact SpeciesConstructor.run_iff.mp rfl

def allocate (n : Nat) (e : Element) : TypedArrays.Species.Ops Meter where
  select := choice n
  construct := fun id args h => if id = 2 ∧ args = .size 0 then
    some (.normal (.object resultId),h) else none
  slots := fun _ => expose (fresh e 0)
  load := fun _ _ => (fresh e 0).capacity

def original (w : Witness) : Witness := {w with id:=0,view:={w.view with buffer:=TypedSpecies.sourceBuffer}}

theorem produced (symbol : Bool) (count n : Nat) (w : Witness) :
    Produced (allocate n w.view.element) (original w) (.size 0)
      (entered symbol count) (.normal (fresh w.view.element 0),returned symbol count n) := by
  have enough : Sufficient (original w).view.element (.size 0) (fresh w.view.element 0) :=
    ⟨⟨_,fresh_length _ _,Nat.le_refl _⟩,rfl⟩
  refine .normal (selected symbol count n) (.normal (a:=.object (fresh w.view.element 0).id)
    (t:=returned symbol count n) rfl ?_)
  exact Prod.ext ((TypedArrays.Species.validated (v:=.object resultId)).mpr
      ⟨TypedSpeciesDefault.valid_result (fresh_length w.view.element 0),enough⟩) rfl

theorem premature (symbol : Bool) {i n : Nat} (earlier : i < n) (bound : n ≤ 2^53) :
    (returned symbol i n).extra.before = false := by
  exact Bool.eq_false_iff.mpr (fun eq => Nat.ne_of_lt earlier
    ((recognized (Nat.le_trans (Nat.le_of_lt earlier) bound) bound).mp eq))
end JsProof.Test262.TypedFilterOrder
