import Test262TypedSpeciesCountImage

/-!
Construct the destination through the captured species constructor.
The sole constructor argument is the requested size. The returned
object can be longer. Only the prefix of that destination is populated,
using typed stores for map/filter and raw bytes for a same-type slice.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesCount
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)

def callArgs (count : Nat) : List V := (TypedArrays.Species.Arguments.size count).values

structure Created (a : Input) (k : Element) (f : Factory) (count n : Nat) : Prop where
  minimum : count ≤ n
  species : Produced (returned customId (.size count) (fresh k n) (capture (callArgs count)))
    (original a k f) (.size count) stored (.normal (fresh k n),capture (callArgs count) stored)
  call : (capture (callArgs count) stored).extra.calls =
    [⟨customId,.object TypedSpeciesRegionArgs.receiverId,[number count]⟩]
  visible : (fresh k n).length = some n
  getter : TypedArrayBrands.enter ((Layout.mk k 0 (some n)).store (.live (n*k.bytes)))
    target [] .length = some (.returned (number n))

theorem getter (k : Element) (n : Nat) :
    TypedArrayBrands.enter ((Layout.mk k 0 (some n)).store (.live (n*k.bytes)))
      target [] .length = some (.returned (number n)) := by
  change some (TypedArrayBrands.Observation.returned (number ((fresh k n).length.getD 0))) = _
  rw [fresh_length]
  rfl

theorem allocated (a : Input) (k : Element) (f : Factory) {count n : Nat} (ok : count ≤ n) :
    Created a k f count n := by
  refine ⟨ok,?_,rfl,fresh_length ..,getter ..⟩
  exact produced (src:=original a k f) (dst:=fresh k n) (args:=.size count)
    installed.chosen ⟨⟨_,fresh_length _ _,ok⟩,rfl⟩ _

def copyWindow (h : Bytes) (start size : Nat) : Bytes := fun j i =>
  if j = outputBuffer then
    if i < size then h TypedArrayStates.bufferId (start+i) else 0
  else h j i

structure Copied (mem : Bytes) (k : Element) (start count : Nat) (post : Bytes) : Prop where
  copied : ∀ i, i < count*k.bytes →
    post outputBuffer i = mem TypedArrayStates.bufferId (start*k.bytes+i)
  zeroes : ∀ i, count*k.bytes ≤ i → post outputBuffer i = 0
  source : ∀ j, j ≠ outputBuffer → ∀ i, post j i = mem j i

theorem copied (mem : Bytes) (k : Element) (start count : Nat) :
    Copied mem k start count (copyWindow mem (start*k.bytes) (count*k.bytes)) := by
  constructor
  · intro i valid
    rw [copyWindow,ite_eq_left rfl,ite_eq_left valid]
  · intro i past
    rw [copyWindow,ite_eq_left rfl,ite_eq_right (Nat.not_lt_of_ge past)]
  · intro j ne i
    rw [copyWindow,ite_eq_right ne]

def blank (mem : Bytes) : Bytes := fun j i => if j = outputBuffer then 0 else mem j i

theorem outside {k n le xs mem last j} {pos : Nat}
    (done : Writes (fresh k n) le pos xs mem last) (different : j ≠ outputBuffer) (i : Nat) :
    last j i = mem j i := by
  induction done with
  | nil => rfl
  | cons _ store _ ih => exact ih.trans (store.outside j i (.inl different))

def Populated (k : Element) (n : Nat) (le : Bool) (xs : Column) (mem post : Bytes) :=
  Writes (fresh k n) le 0 xs (blank mem) post ∧
    ∀ j, j ≠ outputBuffer → ∀ i, post j i = mem j i

inductive Applied (a : Input) (k : Element) (f : Factory) (le : Bool) (mem : Bytes) (n : Nat) :
    Operation → Column → Prop where
  | mapping : Created a k f a.cells.length n → Collected a .map fn k f le mem xs →
      Populated k n le xs mem post →
      Applied a k f le mem n (.mapping fn) xs
  | keeping : Collected a .filter fn k f le mem xs → Created a k f xs.length n →
      Populated k n le xs mem post →
      Applied a k f le mem n (.keeping fn) xs
  | slice : Created a k f (a.cells.drop first).length n →
      Copied mem k first (a.cells.drop first).length post →
      Applied a k f le mem n (.slice first) (a.cells.drop first)

variable {a : Input} {k : Element} {f : Factory} {le : Bool} {mem : Bytes}
  {n : Nat} {op : Operation} {xs : Column}

theorem map_length {fn : Body} (visited : Collected a .map fn k f le mem xs) :
    xs.length = a.cells.length := by
  obtain ⟨_,_,_,_,size,_⟩ := visited
  rw [ite_eq_left rfl] at size
  exact size

theorem applied (ok : a.valid = true) (includeK : k ∈ a.family.elements true)
    (ready : Prepared a.sample k f le mem) (run : image a op = some xs)
    (fits : xs.length ≤ n) (data : transferable a.family xs = true) :
    Applied a k f le mem n op xs := by
  have encoded := (Values.checked_all _ _).mp data k includeK
  have output : ∃ post, Populated k n le xs mem post := by
    have initialized : ∃ post, Writes (fresh k n) le 0 xs (blank mem) post :=
      TypedSpeciesDefault.writes encoded le 0 (blank mem)
    obtain ⟨post,done⟩ := initialized
    refine ⟨post,done,?_⟩
    intro j ne i
    rw [outside done ne i,blank,ite_eq_right ne]
  cases computed ok ready run with
  | mapping steps =>
    obtain ⟨post,writes⟩ := output
    rw [map_length steps] at fits
    exact .mapping (allocated _ _ _ fits) steps writes
  | keeping steps =>
    obtain ⟨post,writes⟩ := output
    exact .keeping steps (allocated _ _ _ fits) writes
  | slice => exact .slice (allocated _ _ _ fits) (copied ..)
end JsProof.Test262.TypedSpeciesCount
