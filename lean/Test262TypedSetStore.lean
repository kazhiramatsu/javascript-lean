import Test262TypedStaticStoreBytes
import Test262TypedSetGate

/-!
An ordered collection of indexed writes. Each edit names the converted
scalar and its decoded result. The executable projection retains the
unwritten prefix, suffix and all earlier effects at abrupt exits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetStore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)

structure Edit where
  index : Nat
  scalar : Datum
  value : Datum
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Edits := List Edit

def image (xs : Column) : Edits → Column
  | [] => xs
  | e::es => (image xs es).set e.index e.value

def Edit.check (n : Nat) (e : Element) (a : Edit) : Bool :=
  decide (a.index < n) && decide (lane e a.scalar = some a.value)

def check (e : Element) (xs : Column) (es : Edits) :=
  decide (normalize e xs = some xs) && es.all (Edit.check xs.length e)

def admitted (k : Family) (xs : Column) (es : Edits) :=
  decide (xs.length ≤ 10) && (k.elements true).all (fun e => check e xs es)

variable {xs : Column} {a : Edit} {es : Edits} {i j : Nat} {x y : Datum}

theorem size (xs : Column) (es : Edits) : (image xs es).length = xs.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => rw [image,List.length_set,ih]

theorem modified (xs : Column) (bound : i < xs.length) (x : Datum) :
    atIndex (xs.set i x) i = some x := by
  induction xs generalizing i with
  | nil => cases bound
  | cons _ _ ih =>
    cases i with
    | zero => rfl
    | succ _ => exact ih (Nat.lt_of_succ_lt_succ bound)

theorem retained (xs : Column) (diff : j ≠ i) (x : Datum) :
    atIndex (xs.set i x) j = atIndex xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ _ ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (diff rfl)
      | succ _ => rfl
    | succ _ =>
      cases j with
      | zero => rfl
      | succ _ => exact ih (fun eq => diff (congrArg Nat.succ eq))

theorem image_here (fits : a.index < xs.length) :
    atIndex (image xs (a::es)) a.index = some a.value :=
  modified _ (by rw [size];exact fits) _

theorem image_away (diff : j ≠ a.index) :
    atIndex (image xs (a::es)) j = atIndex (image xs es) j :=
  retained _ diff _

theorem each {f : Family} {half : Bool} {e : Element}
    (ok : admitted f xs es = true) (seen : e ∈ f.elements half) :
    xs.length ≤ 10 ∧ check e xs es = true := by
  have hit := (Family.admitted _ _ true).mpr ⟨((Family.admitted _ _ _).mp seen).1,.inl rfl⟩
  obtain ⟨small,all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨of_decide_eq_true small,(Values.checked_all _ _).mp all e hit⟩

structure Readable (w : Witness) (le : Bool) (xs : Column) (log : History) : Prop where
  valid : Valid log
  small : xs.length ≤ 10
  size : w.length = some xs.length
  all : ∀ pick, Admits pick log → ∀ j v, atIndex xs j = some v →
    (Snapshot.mk w le (replay pick log)).value j = .primitive v

variable {w : Witness} {le : Bool} {log prior : History}

theorem Readable.canonical (done : Readable w le xs log) : Admits Update.word log :=
  DataViews.canonical done.valid

theorem Readable.read (done : Readable w le xs log) {pick : Encoding}
    (allowed : Admits pick log) (present : atIndex xs i = some x)
    {S : Type} (call : Calls S) (heap : Heap S) (fuel : Nat) :
    TypedArrayIndex.fetch call ⟨w,le,replay pick log⟩ heap (Assign.indexKey i)
      (.object w.id) fuel = some (.normal (.primitive x),heap) := by
  have inside := TypedArrayIndex.in_range.mp ⟨_,present⟩
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside done.small)
  have index := key.valid _ _ done.size inside
  let a := Snapshot.mk w le (replay pick log)
  have result := (TypedArrayIndex.present (a:=a) key.canonical index heap fuel).2.2
  rw [result,done.all pick allowed i x present]

theorem unrelated (done : Writes w le i [x] [y] prior log)
    (pick : Encoding) (diff : j ≠ i) :
    (Snapshot.mk w le (replay pick log)).value j =
      (Snapshot.mk w le (replay pick prior)).value j := by
  cases Nat.lt_or_ge j i with
  | inr high =>
    have gt : i < j := Nat.lt_of_le_of_ne high (Ne.symm diff)
    exact TypedStaticStore.unchanged done pick j gt
  | inl low =>
    unfold Snapshot.value
    apply congrArg
    apply DataViews.pack_congr
    intro m inside
    apply done.earlier
    have earlier : (region w le (j+1)).start ≤ (region w le i).start :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ low) _
    rw [← successive] at earlier
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) earlier
end JsProof.Test262.TypedSetStore
