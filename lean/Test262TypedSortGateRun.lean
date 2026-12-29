import Test262TypedSortGateEntry
import Test262TypedSameType
import ObjectTypedSortAbort

/-!
Each factory initializes a genuine typed receiver. A valid
toSorted callback opens the typed route and allocates a fresh result
before indexed collection. The callback catches occur in user code.
The assertion uses only a bound on calls, so the output permutation on
a zero-call schedule is immaterial.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout target callbackId firstId secondId)
open TypedArrayIndex (Sample Prepared)
open KeyedTable.Read (Reader take datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family raises create binding same finish nat)
open TypedArrayBrands (enter)
open TypedArrays.Order (Allowed Query)
open TypedArrays.Order.Abort (run issue)

def Stopped (xs : Column) (limit : Nat) : Prop :=
  ∀ qs : List Query, Allowed xs qs →
    (run 1 0 qs).called ≤ limit ∧
    ((qs = [] ∧ run 1 0 qs = ⟨0,[],.normal⟩) ∨
      ∃ q tail, qs = q :: tail ∧ q.1 ∈ xs.map Objects.Value.primitive ∧
        q.2 ∈ xs.map Objects.Value.primitive ∧ run 1 0 qs = ⟨1,[issue q],.testError⟩)

theorem stopped {xs : Column} {n : Nat} (bound : 1 ≤ n) : Stopped xs n := by
  intro qs allowed
  exact ⟨Nat.le_trans (TypedArrays.Order.Abort.calls _) bound,TypedArrays.Order.Abort.stop allowed⟩

theorem zero_bad (x : Datum) (xs : Column) : ¬ Stopped (x :: xs) 0 := by
  intro h
  let q : Query := (.primitive x,.primitive x)
  have allowed : Allowed (x :: xs) [q] := by
    intro r hr
    cases hr with
    | head => exact ⟨.head _,.head _⟩
    | tail _ impossible => cases impossible
  exact Nat.not_succ_le_zero _ (h _ allowed).1

def Checked (l : Layout) (cap : Capacity) (copy : Bool) (x : Candidate) :=
  Inherited l cap copy x ∧
  TypedArrayBrands.call (l.store cap) (.object (entry copy).id) target [x.value] =
    some (.fail .comparator)

def Checks (p : Program) (f : Factory) (le : Bool) (k : Element) (mem : DataViews.Bytes) : Prop :=
  let l := p.sample.request.layout k f
  let cap := Capacity.live (p.sample.request.capacity k)
  match p.op with
  | .bad copy xs => xs ≠ [] ∧ TypedSpan.Every (Checked l cap copy) xs
  | .stop n =>
    Inherited l cap true .function ∧
    TypedArrayBrands.call (l.store cap) (.object (entry true).id) target [Candidate.function.value] = none ∧
    TypedSameType.Allocated k p.input.length ∧
    TypedSpan.Indexed (p.sample.record k f) le mem p.input ∧
    Stopped p.input n

def Action.verify : Action → Bool
  | .bad _ xs => !xs.isEmpty && xs.all Candidate.reject
  | .stop n => decide (1 ≤ n)

theorem checks {p : Program} {f : Factory} {le : Bool} {k : Element} {mem : DataViews.Bytes}
    (init : Prepared p.sample k f le mem) (short : p.input.length ≤ 10)
    (verified : p.op.verify = true) : Checks p f le k mem := by
  let l := p.sample.request.layout k f
  let cap := Capacity.live (p.sample.request.capacity k)
  unfold Checks
  cases op : p.op with
  | bad copy xs =>
    rw [op,Action.verify,Bool.and_eq_true] at verified
    refine ⟨?_,TypedSpan.every ?_⟩
    · intro impossible
      have nonempty := verified.1
      rw [impossible] at nonempty
      cases nonempty
    intro x seen
    exact rejects _ _ _ ((Values.checked_all _ _).mp verified.2 _ seen)
  | stop n =>
    rw [op,Action.verify,decide_eq_true_eq] at verified
    have found := lookup l cap true .function
    have live : TypedArrays.validate (l.store cap).slots (l.store cap).load target =
        .normal (l.record cap) := init.allocated.validated
    refine ⟨found,found.2.trans ?_,TypedSameType.allocated _ _,
      TypedSpan.indexed init.length short ?_,stopped verified⟩
    · rw [TypedArrayBrands.comparison_valid (callable l cap)]
      change TypedArrayBrands.checkReceiver (l.store cap) target = none
      rw [TypedArrayBrands.checkReceiver,live]
    · intro i x seen
      exact init.liveValue rfl i seen
end JsProof.Test262.TypedSortGate
