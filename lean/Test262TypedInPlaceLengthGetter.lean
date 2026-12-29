import Test262TypedCallbackLengthRead
import Test262TypedReversePaint
import NumberOrder

/-!
Three length shadows. Getters triggered by compareArray(result,sample)
run only after the Script's zero-count assertion. Keys reached by native
indexed processing are classified independently of the shadow objects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open Assign (lengthKey)
open TypedCallbackLength (Shadow installed parent concrete ownBase)
open TypedCallbackLength.Read (namedDescriptor fixedFactory counter proto view)
open TypedArrayIndex (Classified)
open Properties (Applied)
open TypedColumn (ready built witness input normalize)

inductive Area where
  | reverse | sort
  deriving Repr, Lean.ToExpr, DecidableEq

def Area.name : Area → String
  | .reverse => "reverse"
  | .sort => "sort"

def Preserved (op : Area) (a b : Object) :=
  b.prototype = a.prototype ∧ b.own (key op.name) = a.own (key op.name)

structure Installed (op : Area) (e : Element) : Prop where
  common : ∃ next, Applied parent lengthKey (Shadow.counted.fields 2) next ∧ Preserved op parent next
  intermediate : ∃ next, Applied (concrete e) lengthKey (Shadow.counted.fields 1) next ∧
    Preserved op (concrete e) next
  instanceGetter : TypedCallbackLength.Installation e .counted false
  method : Preserved op (ownBase e) (installed e .counted false)

theorem installation (op : Area) (e : Element) : Installed op e := by
  have different : key op.name ≠ lengthKey := by cases op <;> decide
  have preserve : ∀ {a b : Object} {d : Properties.Fields}, Applied a lengthKey d b →
      Preserved op a b := fun step => ⟨step.frame.1,step.frame.2.2 _ different⟩
  obtain ⟨mid,next,top⟩ := TypedCallbackLength.chain e .counted
  have localGetter := TypedCallbackLength.installation e .counted false
  exact ⟨⟨next,top,preserve top⟩,⟨_,mid,preserve mid⟩,localGetter,preserve localGetter.applied⟩

def current (e : Element) (n : Nat) : Heap Nat := ⟨[installed e .counted false],n⟩

def Reads (e : Element) (n : Nat) :=
  Get Shadow.counted.get (current e n) 0 lengthKey (.object 0) 1
    (.normal (num 0),current e (n+1))

theorem reads (e : Element) (n : Nat) : Reads e n := get_iff.mpr rfl

structure Compared (e : Element) (start stop : Nat) : Prop where
  rhs : Reads e start
  lhs : Reads e (start+1)
  same : (num 0 : V) = num 0
  test : Reads e (start+2)
  empty : (Number.ofNat 0).lt (Number.ofNat 0) = false
  count : stop = start+3

theorem compared (e : Element) (n : Nat) : Compared e n (n+3) :=
  ⟨reads _ _,reads _ _,rfl,reads _ _,Number.lt_irrefl _,rfl⟩

def visit (i count : Nat) := if Assign.indexKey i = lengthKey then count+1 else count

theorem ignored {i : Nat} (proof : KeyProof i) (c : Nat) : visit i c = c := by
  have unique := proof.canonical
  have other : Assign.indexKey i ≠ lengthKey := by
    intro bad
    rw [bad] at unique
    cases unique.unique TypedCallbackLength.ordinary
  rw [visit,ite_eq_right other]

def turnover (lo hi calls : Nat) := visit hi (visit lo (visit hi (visit lo calls)))

inductive Watched (w : Witness) (le : Bool) (n : Nat) :
    Nat → History → History → Nat → Nat → Prop where
  | done : Watched w le n (n/2) s s c c
  | more : i < n/2 → TypedSwaps.Swap w le i (upper n i) s r →
      Watched w le n (i+1) r t (turnover i (upper n i) c) d → Watched w le n i s t c d

theorem silent {w : Witness} {le : Bool} {n i : Nat} {s t : History}
    (run : Steps w le n i s t) (c : Nat) : Watched w le n i s t c c := by
  induction run with
  | done => exact .done
  | more go pair _ ih =>
    refine .more go pair ?_
    rw [turnover,ignored pair.right,ignored pair.left,ignored pair.right,ignored pair.left]
    exact ih

def linear : Nat → Nat → Nat → Nat
  | _,0,c => c
  | start,n+1,c => linear (start+1) n (visit start c)

theorem noReads {n : Nat} (names : TypedSwaps.Named n) (c : Nat) : linear 0 n c = c := by
  suffices all : ∀ i work, i+work = n → linear i work c = c by exact all _ _ (Nat.zero_add _)
  intro i work total
  induction work generalizing i with
  | zero => rfl
  | succ work ih =>
    rw [Nat.add_succ,← Nat.succ_add] at total
    have ok : i < n := by rw [← total];exact Nat.le_add_right _ _
    rw [linear,ignored (names i ok)]
    exact ih _ total
end JsProof.Test262.TypedInPlaceLength
