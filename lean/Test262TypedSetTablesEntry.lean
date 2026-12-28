import Test262TypedSetTablesReady

/-!
The same typed source persists throughout a batch of fresh targets.
When the source aliases a destination, use the initial prefix of this
specific view. Shared blocks use identical typed operations under the
one-agent premise.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTables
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
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
def Entry.support (r : Entry) (policy : Policy) (s : Source) :=
  r.chosen.support policy r.initial &&
  decide (r.count ≤ r.initial.length ∧ r.offset+(s.cells r).length ≤ r.initial.length ∧
    overlay r.initial (s.cells r) r.offset = r.expected)

def Entry.ready (r : Entry) (e : Element) := r.initial.all (exactCell e)

def Entry.target (r : Entry) (e : Element) (f : Factory) :=
  view r.chosen r.initial e f

def Entry.source (r : Entry) (s : Source) (e : Element) (f : Factory) :=
  s.view (r.target e f) f r.count

def Entry.displacement (r : Entry) : V := .primitive (.number (.ofNat r.offset))

structure Before (s : Source) (r : Entry) (e : Element) (f : Factory) (le : Bool)
    (src dst : Bytes) : Prop where
  original : Initialized r.chosen r.initial e f le dst
  lookup : ∀ cap, TypedSetGate.Lookup
    (TypedStaticStore.layout r.initial.length e (r.chosen.select f)) cap
  geometry : Pair (r.source s e f) (r.target e f) (s.cells r).length r.initial.length
  kind : big (r.source s e f).view.element = big (r.target e f).view.element
  exact : (s.cells r).all (exactCell (r.target e f).view.element) = true
  sourceRead : Contents (r.source s e f) le (s.pair src dst) (s.cells r)
  targetRead : Contents (r.target e f) le (s.pair src dst) r.initial

variable {s : Source} {r : Entry} {e : Element} {f : Factory} {le : Bool} {src dst : Bytes}
  {flags : Features} {policy : Policy}

theorem take_cells {xs : Column} (ok : xs.all (exactCell e) = true) (n : Nat) :
    (xs.take n).all (exactCell e) = true := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons _ _ ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    cases n with
    | zero => rfl
    | succ n => exact Bool.and_eq_true_iff.mpr ⟨ok.1,ih ok.2 n⟩

theorem paired (setup : s.Prepared e f le src) (readable : s.ready e = true)
    (initial : Initialized r.chosen r.initial e f le dst)
    (cells : r.ready e = true) (fits : r.count ≤ r.initial.length) :
    Before s r e f le src dst := by
  have bound := Nat.le_trans initial.small (show 10 ≤ 4096 by decide)
  cases s with
  | slice =>
    refine ⟨initial,fun _ => TypedSetGate.lookup _ _,?_,rfl,take_cells cells r.count,
      TypedSetCopy.first_cells initial.exact r.count,initial.exact⟩
    change Pair _ _ (r.initial.take r.count).length r.initial.length
    rw [List.length_take,Nat.min_eq_left fits]
    exact TypedSetCopy.shared fits bound
  | fixed how ctor ys =>
    change Initialized how ys (ctor.choose e) f le src at setup
    rw [Source.ready,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at readable
    exact ⟨initial,fun _ => TypedSetGate.lookup _ _,
      TypedSetCopy.apart (Nat.le_trans setup.small (by decide)) bound,readable.1.1,
      readable.2,TypedSetCopy.merge_source setup.exact,TypedSetCopy.merge_target initial.exact⟩

structure Completed (s : Source) (r : Entry) (e : Element) (f : Factory)
    (le : Bool) (src dst last : Bytes) : Prop where
  initial : Before s r e f le src dst
  run : Transferred (r.source s e f) (r.target e f) le r.displacement r.offset
    r.initial (s.cells r) (s.pair src dst) last
  shape : (r.target e f).length = some r.expected.length
  values : Contents (r.target e f) le last r.expected
  retained : ∀ kind ctor xs, s = .fixed kind ctor xs →
    (∀ i, last secondary i = src bufferId i) ∧ Contents (r.source s e f) le last xs

theorem completed (supply : s.Prepared e f le src) (readable : s.ready e = true)
    (ok : r.support policy s = true) (cells : r.ready e = true)
    (visit : f ∈ policy.visits flags) : ∃ dst last, Completed s r e f le src dst last := by
  rw [Entry.support,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨valid,inside,space,claim⟩ := ok
  obtain ⟨dst,made⟩ := initialized valid cells visit le
  have before := paired supply readable made cells inside
  have small : r.offset ≤ 2^53 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans space
    (Nat.le_trans made.small (by decide)))
  obtain ⟨last,ran⟩ := transferred (x:=r.displacement) before.geometry before.kind space rfl
    (ArraySearch.trunc_nat small) before.exact before.sourceRead
  refine ⟨dst,last,before,ran,?_,?_,?_⟩
  · rw [← claim,TypedSetCopy.overlay,TypedSetCopy.applyAt_length]
    exact before.geometry.target.size
  · rw [← claim]
    exact ran.read before.targetRead before.sourceRead
  · intro kind ctor xs eq
    cases eq
    have different : secondary ≠ bufferId := by decide
    exact ⟨fun i => ran.other different i,ran.source different before.sourceRead⟩
end JsProof.Test262.TypedSetTables
