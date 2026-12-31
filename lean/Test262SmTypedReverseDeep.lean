import Test262SmTypedReverseSwap

/-!
Observe both arrays through their own backing stores. Include the enumerable and iterator branches of the pinned deepEqual helper for Float16Array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedReverse
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open SmTypedClone (ValuesFit)
open SmTypedAcross (Returned donorTag finishAs source)
open SmTypedShell (order)
open TypedColumn (Normalized Converts)
open DataViews (Update History Encoding Admits replay)
open TypedReverse (row)
open TypedSwaps (Cells)

open SmTypedMapped (Arg Permitted Born ReadyView allowed allowed_iff slot result approve)
open TypedArrays.Mirror (window upper)

open TypedArrays.Keys (plan emit active)
open SmTypedWalk (AllSteps)

-- The pinned harness uses indexed equality for the original typed arrays
-- and structural equality followed by iterable equality for Float16Array.
inductive Branch where
  | indexed
  | structural

def branch (e : Element) : Branch :=
  match e with
  | .float16 => .structural
  | _ => .indexed

def ValueAt (a : Snapshot) (i : Nat) (x : Datum) :=
  ∀ (S : Type) (heap : Heap S), TypedArrayIndex.inspect a heap (Assign.indexKey i) =
    some (some (.fresh (.primitive x)))

structure Exposes (a : Snapshot) (xs : Column) : Prop where
  length : a.record.length = some xs.length
  indexed : TypedRange.Indexed a.record a.little a.bytes xs
  keys : (plan a.record {}).expand = emit 0 xs.length []
  enumerable : ∀ i x, atIndex xs i = some x → ValueAt a i x
  iterator : AllSteps a .value xs

theorem exposes {xs : Column} (made : Cells w le xs.length (row xs) s)
    (size : w.length = some xs.length) (short : xs.length ≤ 10)
    (allowed : Admits pick s) : Exposes ⟨w,le,replay pick s⟩ xs := by
  have stored := SmTypedMapped.reads made allowed
  have here : ∀ i x, atIndex xs i = some x →
      (Snapshot.mk w le (replay pick s)).value i = .primitive x := by
    intro i x hit
    have r := stored i x hit
    rw [Nat.zero_add] at r;exact r
  refine ⟨size,TypedRange.indexed size short here,?_,?_,
    SmTypedWalk.allSteps _ stored size short⟩
  · change (plan w {}).expand = _
    rw [active size]
    rfl
  · intro i x hit S h
    have index := SmTypedClone.within hit
    have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le index short)
    have ok := (TypedArrayIndex.present (a:=⟨w,le,replay pick s⟩)
      key.canonical (key.valid _ _ size index) h 0).1
    rw [here i x hit] at ok
    exact ok

-- Both arrays have the same brand. Structural comparison sorts identical
-- key vectors. Every indexed comparison succeeds in *any* key order.
def Structural (a b : Snapshot) (xs : Column) :=
  (plan a.record {}).expand = (plan b.record {}).expand ∧
    (∀ i x, atIndex xs i = some x → ValueAt a i x ∧ ValueAt b i x) ∧
    AllSteps a .value xs ∧ AllSteps b .value xs

def Compared (e : Element) (a b : Snapshot) (xs : Column) :=
  a.record.view.element = e ∧ b.record.view.element = e ∧
    a.record.length = b.record.length ∧
    TypedRange.Indexed a.record a.little a.bytes xs ∧
    TypedRange.Indexed b.record b.little b.bytes xs ∧
    (∀ i x y, atIndex xs i = some x → atIndex xs i = some y →
      HarnessDeep.scalar (.primitive x) (.primitive y) = true) ∧
    (branch e = .structural → Structural a b xs)

theorem compare (left : Exposes a xs) (right : Exposes b xs)
    (x : a.record.view.element = e) (y : b.record.view.element = e) : Compared e a b xs := by
  refine ⟨x,y,left.length.trans right.length.symm,left.indexed,right.indexed,?_,fun _ =>
    ⟨left.keys.trans right.keys.symm,fun i z h =>
      ⟨left.enumerable i z h,right.enumerable i z h⟩,left.iterator,right.iterator⟩⟩
  intro i p q hp hq
  cases hp.symm.trans hq
  exact (HarnessDeep.scalar_iff ..).mpr rfl

theorem brand (c : Ctor) (a : Arg) : (slot c a).view.element = c.element := by
  unfold slot result finishAs;split <;> rfl

structure EqualAfter (c : Ctor) (a b : Arg) (le : Bool) (s t u v w : History) : Prop where
  first : Born c a le s t
  exchange : Exchange c a le t u
  second : Born c b le v w
  compared : ∀ i j, Admits i u → Admits j w →
    Compared c.element ⟨slot c a,le,replay i u⟩ ⟨slot c b,le,replay j w⟩
      (a.mirror.column c.element)
  actual : Admits Update.word u ∧ Admits Update.word w

theorem equal_after (original : ReadyView c a) (expected : ReadyView c b)
    (eq : b.raw = a.raw.reverse) (le : Bool) :
    ∃ s t u v w, EqualAfter c a b le s t u v w := by
  obtain ⟨s,t,first⟩ := original.born le
  obtain ⟨u,exchange⟩ := swap original first
  obtain ⟨v,w,second⟩ := expected.born le
  refine ⟨s,t,u,v,w,first,exchange,second,?_,
    DataViews.canonical exchange.after.valid,DataViews.canonical second.finalCells.valid⟩
  intro i j left right
  have size : (slot c a).length = some (a.mirror.column c.element).length := by
    rw [Arg.rev_column,List.length_reverse,original.length]
  have same : a.mirror.column c.element = b.column c.element := by
    rw [Arg.column,Arg.reflected,Arg.column,eq]
  have post := exchange.after
  rw [same] at post size ⊢
  exact compare (exposes post size expected.short left)
    (exposes second.finalCells expected.length expected.short right) (brand ..) (brand ..)

end JsProof.Test262.SmTypedReverse
