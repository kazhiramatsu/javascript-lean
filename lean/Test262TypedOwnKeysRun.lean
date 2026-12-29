import Test262TypedOwnKeysRead

/-!
View production is independent of the desired key list. For subarray,
both native species argument shapes and the actual sharing extent are
derived from the requested start and the current tracking status.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayIndex (Prepared)
open TypedArrays.Keys (plan Ordinary)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding family finish nat)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open ByteConversions (Column)
open Assignments (ascii)

open TypedArrays.Keys (Plan emit)
open TypedWindow (Observed output)
open TypedArrayInstances (empty)
open TypedArrayStates (Layout targetId)

def emptyView (e : Element) : Witness :=
  ⟨(TypedArrayInstances.initial.withBuffer e 0).next,TypedArrayInstances.initial.view e 0,.live (0*e.bytes)⟩

def part (xs : Column) (i : Nat) : TypedWindow.Row :=
  ⟨⟨.subarray,num i,.undef⟩,xs.drop i⟩

def Source.check (family : Family) : Source → Bool
  | .empty => true
  | .factory xs start =>
    let src : Input := ⟨family,xs⟩
    (src.sample.check && decide (xs.length ≤ 10)) &&
      match start with
      | none => true
      | some i => (part xs i).check src .absent

def Source.size : Source → Nat
  | .empty => 0
  | .factory xs none => xs.length
  | .factory xs (some i) => (part xs i).expected.length

inductive Made (family : Family) (e : Element) (f : Factory) (le : Bool) :
    Source → Witness → Prop where
  | empty : TypedArrayInstances.Created e 0 TypedArrayInstances.initial → Made family e f le .empty (emptyView e)
  | direct (prep : Prepared (Input.mk family xs).sample e f le mem) :
      Made family e f le (.factory xs none) (original ⟨family,xs⟩ e f)
  | region (prep : Prepared (Input.mk family xs).sample e f le mem)
      (sub : Observed ⟨family,xs⟩ e f le mem .absent (part xs i) cut events) :
      Made family e f le (.factory xs (some i))
        (output (original ⟨family,xs⟩ e f) cut .subarray)

theorem produced {family : Family} {e : Element} {f : Factory} {flags : Features} {half : Bool}
    {a : Source} (ok : a.check family = true) (element : e ∈ family.elements half)
    (factory : f ∈ factories .mutable flags) (le : Bool) :
    ∃ w, Made family e f le a w ∧ w.length = some a.size := by
  cases a with
  | empty =>
    refine ⟨_,.empty (empty e),?_⟩
    have live : (TypedArrayInstances.initial.view e 0).Fits (0*e.bytes) :=
      (TypedArrays.fixed_iff (count:=0) rfl).mpr (Nat.le_of_eq (Nat.zero_add _))
    exact TypedArrays.live_length live
  | factory xs start =>
    obtain ⟨pre,read⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨input,small⟩ := Bool.and_eq_true_iff.mp pre
    obtain ⟨mem,ready⟩ := TypedArrayIndex.prepared (k:=e) (half:=half) (f:=f) (flags:=flags)
      (s:=(Input.mk family xs).sample) input element factory le
    cases start with
    | none => exact ⟨_,.direct ready,TypedSpecies.length (a:=⟨family,xs⟩) ready⟩
    | some i =>
      obtain ⟨cut,log,done⟩ := TypedWindow.successful (a:=⟨family,xs⟩) (env:=.absent)
        (r:=part xs i) ready (of_decide_eq_true small) read
      exact ⟨_,.region ready done,done.size⟩

def Row.check (family : Family) (s : Style) (r : Row) :=
  r.source.check family && decide (r.source.size ≤ 10 ∧ r.expected.length ≤ 14 ∧
    r.expected = emit 0 r.source.size (subject s).ownKeys)

structure Returned (w : Witness) (s : Style) (expected : List Key) : Prop where
  writes : Native s
  ordered : (plan w (subject s)).expand = expected
  distinct : expected.Nodup
  array : ∀ proto, TypedArrays.Keys.Created (plan w (subject s)) proto

theorem returned {w : Witness} {keys : List Key} {n : Nat} {s : Style}
    (len : w.length = some n) (small : n ≤ 10) (fit : keys.length ≤ 14)
    (expected : keys = emit 0 n (subject s).ownKeys) : Returned w s keys := by
  have setup := native s
  have count := TypedArrays.Keys.active (o:=subject s) len
  have same : (plan w (subject s)).expand = keys := by rw [count,expected];rfl
  refine ⟨setup,same,?_,TypedArrays.Keys.created ?_⟩
  · rw [← same]
    exact TypedArrays.Keys.distinct setup.names setup.unique (by
      rw [count];exact Nat.le_trans small (by decide))
  · rw [same]
    exact Nat.le_trans fit (by decide)
end JsProof.Test262.TypedOwnKeys
