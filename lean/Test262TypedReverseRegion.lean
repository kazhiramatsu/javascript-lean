import Test262TypedSwapsZero
import Test262TypedSpan
import ObjectTypedRegion

/-!
Model two identities sharing an aligned 64-byte buffer. Brand checks use
actual receiver slots. The getter projection addresses one receiver at a time.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedReverse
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
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)

def method : Entry := ⟨22,.prototype,"reverse",0,.validate⟩

structure Opened (w : Witness) : Prop where
  resolved : resolve .prototype "reverse" = some method
  inherited : let k := TypedArrayProperties.propertyKey (.named "reverse")
    let h := TypedArrayFamily.projection w.view.element .prototype (.named "reverse")
    ∀ fn : Calls Unit, Get fn h (TypedArrayFamily.address .prototype w.view.element) k
      (.object w.id) 2 (.normal (.object method.id),h)
  validated : ∀ slots load, slots w.id = some w.view → load w.view.buffer = w.capacity →
    TypedArrays.validate slots load (.object w.id) = .normal w

theorem opened {w : Witness} {m : Nat} (live : w.capacity = .live m) (fits : w.view.Fits m) :
    Opened w := by
  have found : resolve .prototype "reverse" = some method := rfl
  obtain ⟨missing,installed⟩ := TypedArrayStates.method_link found
  refine ⟨found,fun _ => ⟨_,TypedArrayFamily.inherited missing installed _,.data⟩,?_⟩
  intro slots load read observe
  refine TypedArrays.accepted_iff.mpr ⟨_,_,m,rfl,read,observe.trans live,fits,?_⟩
  rw [← live]

def capacity := 64
def layout (e : Element) (n : Nat) : Layout := ⟨e,0,some n⟩
def full (e : Element) := capacity / e.bytes
def witness (e : Element) (id n : Nat) : Witness := ⟨id,(layout e n).view,.live capacity⟩

def input (e : Element) (len : Option Nat) : TypedArrays.Region.Input Unit :=
  ⟨e,bufferId,true,fun s => (.ok 0,s),len.map (fun n s => (.ok n,s)),fun _ => .live capacity⟩

def SameBacking (x y : Witness) :=
  x.id ≠ y.id ∧ x.view.buffer = bufferId ∧ Common x y ∧ x.capacity = y.capacity

def slots (x y : Witness) : TypedArrays.Slots := fun id =>
  if id = x.id then some x.view else if id = y.id then some y.view else none

def load : TypedArrays.Observe := fun id => if id = bufferId then .live capacity else .detached

structure Prepared (e : Element) (id n : Nat) (len : Option Nat) : Prop where
  created : TypedArrays.Region.Constructed (input e len) id () (.ok (witness e id n),())
  entry : Opened (witness e id n)
  size : (witness e id n).length = some n
  focus : {witness e id n with id:=targetId} = (layout e n).record (.live capacity)
  getters : TypedCtorNew.Access (layout e n) capacity .length (number n) ∧
    TypedCtorNew.Access (layout e n) capacity .buffer (.object bufferId)
  names : TypedSwaps.Named n

variable {e : Element} {id n m : Nat} {len : Option Nat}

theorem prepared (bound : n * e.bytes ≤ capacity)
    (created : TypedArrays.Region.Constructed (input e len) id () (.ok (witness e id n),())) :
    Prepared e id n len := by
  have fits : (layout e n).view.Fits capacity :=
    (TypedArrays.fixed_iff (count:=n) rfl).mpr ((Nat.zero_add _).symm ▸ bound)
  have size : (witness e id n).length = some n := TypedArrays.live_length fits
  have read := TypedCtorNew.lengths (layout e n) capacity
  have norm : ((layout e n).record (.live capacity)).length = some n :=
    TypedArrays.live_length fits
  rw [norm] at read
  have small : n ≤ capacity :=
    Nat.le_trans (Nat.le_mul_of_pos_right n e.positive) bound
  exact ⟨created,opened rfl fits,size,rfl,read,fun _ h => TypedIndices.bounded
    (Nat.lt_of_lt_of_le h small)⟩

theorem explicitCount (e : Element) (id : Nat) {n : Nat} (small : n ≤ 8) :
    Prepared e id n (some n) := by
  have bound : n * e.bytes ≤ capacity :=
    Nat.le_trans (Nat.mul_le_mul_right _ small) (by cases e <;> decide)
  apply prepared bound
  apply TypedArrays.Region.Constructed.aligned (start:=0) (t:=()) rfl (Nat.zero_mod _)
  exact .supplied (conv:=fun s => (.ok n,s)) (n:=n) (t:=()) rfl rfl
    (.success (size:=capacity) rfl (.explicit (by change 0 + n * e.bytes ≤ capacity;rw [Nat.zero_add];exact bound)))

theorem entire (e : Element) (id : Nat) : Prepared e id (full e) none := by
  have bound : full e * e.bytes ≤ capacity := by cases e <;> decide
  have aligned : capacity % e.bytes = 0 := by cases e <;> decide
  apply prepared bound
  apply TypedArrays.Region.Constructed.aligned (start:=0) (t:=()) rfl (Nat.zero_mod _)
  exact .omitted rfl (.success (size:=capacity) rfl (.implicit rfl aligned (Nat.zero_le _)))

structure Together (e : Element) (n m : Nat) : Prop where
  aliasing : SameBacking (witness e targetId n) (witness e secondId m)
  checks : let x := witness e targetId n
    let y := witness e secondId m
    TypedArrays.validate (slots x y) load (.object x.id) = .normal x ∧
    TypedArrays.validate (slots x y) load (.object y.id) = .normal y

theorem together {len2 : Option Nat} (first : Prepared e targetId n len)
    (other : Prepared e secondId m len2) : Together e n m := by
  refine ⟨⟨show targetId ≠ secondId by decide,rfl,⟨rfl,rfl,rfl⟩,rfl⟩,
    first.entry.validated _ _ rfl rfl,other.entry.validated _ _ rfl rfl⟩
end JsProof.Test262.TypedReverse
