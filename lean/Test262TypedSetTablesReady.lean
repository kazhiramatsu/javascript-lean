import Test262TypedSetTablesRead

/-!
Validate the helper allocation, complete initialization and concrete
contents for every byte order. SharedArrayBuffer inputs are created in
this realm with no other agent attached. Each assignment sequence covers
the entire freshly zeroed storage in increasing order.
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
open TypedArrayIndex (Sample Prepared)
open DataViews (zeros)

def permitted : Datum → Bool
  | .number .nan => false
  | .number _ | .big _ => true
  | _ => false

def Supply.support (origin : Supply) (policy : Policy) (xs : Column) :=
  decide (xs.length ≤ 10 ∧ (origin = .factory → policy = .mutable)) &&
  xs.all permitted

def Supply.example (how : Supply) (xs : Column) : Sample :=
  ⟨.all,decide (how = .factory),decide (how = .shared),false,xs⟩

def view (how : Supply) (xs : Column) (e : Element) (f : Factory) :=
  record xs.length e (how.select f)

structure Initialized (how : Supply) (xs : Column) (e : Element) (f : Factory)
    (le : Bool) (h : Bytes) : Prop where
  small : xs.length ≤ 10
  prepared : Prepared (how.example xs) e (how.select f) le h
  size : (view how xs e f).length = some xs.length
  exact : Contents (view how xs e f) le h xs

variable {how : Supply} {xs : Column} {e : Element} {f : Factory} {flags : Features}
  {policy : Policy} {le : Bool} {h : Bytes}

theorem selected (ok : how.support policy xs = true)
    (visit : f ∈ policy.visits flags) :
    how.select f ∈ (how.example xs).options flags := by
  have based := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
  cases how with
  | factory =>
    have only := based rfl
    rw [only] at visit
    exact visit
  | shared | literal =>
    change Factory.passthrough ∈ flags.direct
    rw [flags.only_passthrough];exact .head _

theorem equal_record (how : Supply) (xs : Column) (e : Element) (f : Factory) :
    (how.example xs).record e (how.select f) = view how xs e f := by
  cases how <;> rfl

theorem initialized (ready : how.support policy xs = true)
    (cells : xs.all (exactCell e) = true) (visit : f ∈ policy.visits flags)
    (le : Bool) : ∃ h, Initialized how xs e f le h := by
  have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp ready).1).1
  have bound := Nat.le_trans small (show 10 ≤ 4096 by decide)
  have size : (how.example xs).request.ok e = true := by
    cases how <;> exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound,rfl⟩
  have first := selected ready visit
  have built := TypedArraySetup.built size (TypedArrayIndex.chosen first)
  let w := (how.example xs).record e (how.select f)
  obtain ⟨mem,put⟩ := TypedArrayIndex.fill (w:=w) cells le 0 zeros
  have mk : Prepared (how.example xs) e (how.select f) le mem := by
    refine ⟨built,TypedArrayIndex.length size _,put,fun _ => TypedArraySetup.detach _ _,?_⟩
    cases how
    · intro impossible;cases impossible
    · exact fun _ => ⟨rfl,rfl⟩
    intro impossible;cases impossible
  refine ⟨mem,small,mk,TypedStaticStore.length bound e _,?_⟩
  rw [← equal_record]
  intro i d hit
  have read := put.read hit
  rw [Nat.zero_add] at read
  exact read

def Source.support (policy : Policy) : Source → Bool
  | .slice => true
  | .fixed kind _ xs => kind.support policy xs

def Source.ready (e : Element) : Source → Bool
  | .slice => true
  | .fixed _ ctor xs =>
    decide (big (ctor.choose e) = big e) &&
      xs.all (exactCell (ctor.choose e)) && xs.all (exactCell e)

def Source.Prepared (e : Element) (f : Factory) (le : Bool) (h : Bytes) : Source → Prop
  | .slice => True
  | .fixed kind ctor xs => Initialized kind xs (ctor.choose e) f le h

def Source.view (s : Source) (b : Witness) (f : Factory) (count : Nat) :=
  match s with
  | .slice => prefixView b count
  | .fixed kind ctor xs => fresh xs.length (ctor.choose b.view.element) (kind.select f)

def Source.cells (s : Source) (r : Entry) :=
  match s with
  | .slice => r.initial.take r.count
  | .fixed _ _ xs => xs

def Source.pair (s : Source) (src dst : Bytes) :=
  match s with
  | .slice => dst
  | .fixed .. => merge src dst

theorem acquire {s : Source} (ok : s.support policy = true) (cells : s.ready e = true)
    (visit : f ∈ policy.visits flags) (le : Bool) :
    ∃ h, s.Prepared e f le h := by
  cases s with
  | slice => exact ⟨zeros,trivial⟩
  | fixed how ctor xs =>
    rw [Source.ready,Bool.and_eq_true,Bool.and_eq_true] at cells
    exact initialized (how:=how) (xs:=xs) ok cells.1.2 visit le
end JsProof.Test262.TypedSetTables
