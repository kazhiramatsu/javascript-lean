import FlowTypedImmutablePrepare

/-! The shared immutable-only factory run. Concrete byte writes may
select another representative of the same pointwise memory. The
transfer preconditions depend on capacities and the two layouts. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableTrial
open Objects.TypedArrays.Immutable (Access World Protection Method)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes zeros)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open ByteConversions (Column)
open TypedArrayFamily (Family Factory Features)
variable {e : Element} {le : Bool} {m : Method} {w : World} {n i : Nat}
  {s t : Bytes} {xs ys : Column} {x : Datum}
open TypedImmutableGate (full initial)
open Flow.Linear (isolate isolate_iff)
open Objects.TypedArrays.Immutable (Fresh transferred)
open Flow.TypedLocks (move move_iff)
open Flow (Runs)

def freeze (e : Element) (le : Bool) (xs : Column) : Code Unit World :=
  (isolate zeros (TypedFill.fill (full e xs.length 0) le 0 xs)).bind fun src =>
    (isolate (initial e xs.length src.2)
      (move (full e xs.length 0) (full e xs.length 1) xs.length)).bind fun result =>
      .done result.2

open Objects.TypedArrays.Transfer (Octets)
theorem same_bytes {src dst : Octets}
    {u v : Bytes} (same : TypedFill.Same s t)
    (a : Objects.TypedArrays.Transfer.Moved src dst s n u) (b : Objects.TypedArrays.Transfer.Moved src dst t n v) :
    TypedFill.Same u v := by
  intro id p
  by_cases eq : id = dst.block
  · by_cases lo : p < dst.start
    · exact (a.outside (.inr (.inl lo))).trans ((same _ _).trans (b.outside (.inr (.inl lo))).symm)
    by_cases hi : dst.start+n ≤ p
    · exact (a.outside (.inr (.inr hi))).trans ((same _ _).trans (b.outside (.inr (.inr hi))).symm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
    have live : j < n := Nat.lt_of_add_lt_add_left (Nat.lt_of_not_ge hi)
    subst id
    exact (a.inside live).trans ((same _ _).trans (b.inside live).symm)
  exact (a.outside (.inl eq)).trans ((same _ _).trans (b.outside (.inl eq)).symm)

theorem frozen (ready : Moved e le xs w) :
    ∃ t, Trace (freeze e le xs) () t () ∧ t.load 0 = .detached ∧ t.locked 2 = true ∧
      TypedFill.Same t.bytes w.bytes := by
  obtain ⟨s,⟨⟨mem,wrote,same,_⟩,_⟩,copied⟩ := ready.1
  have prior := move_iff.mp copied
  have start := prior.start
  have basis : Fresh (initial e xs.length mem) (full e xs.length 0) (full e xs.length 1)
      xs.length := ⟨start.live,start.usable,start.apart,start.same,start.original,start.full,
      start.first,start.next,start.sourceCapacity,start.targetCapacity,start.fixed⟩
  have out := transferred basis
  refine ⟨_,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨_,(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp wrote,rfl⟩,Runs.bind_iff.mpr
    ⟨_,(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (move_iff.mpr out),rfl⟩,.done⟩⟩),
    out.sourceGone,?_,same_bytes same out.copied.transfer prior.copied.transfer⟩
  exact out.immutable

end JsProof.Test262.ImmutableTrial
