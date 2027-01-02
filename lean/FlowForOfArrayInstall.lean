import FlowForOfArrayWalk
import Test262ForOfArray

/-!
Install the getter on a fresh empty array. A first value pull throws
with the actual receiver and no arguments. No body runs. In contrast
the keys iterator observes the index with no getter effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfArrayComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ForOf.Sparse (Slots Atom Method Store Compared Inspected realm calls receiver number Log Walk)
open Objects.Assign (indexKey lengthKey)
open AnnexIteration (pull pull_iff)
variable {xs : Slots} {o : Objects.Object} {m : Method} {i n : Nat} {r : ForOf.Sparse.Result}
  {lines : Log} {line : List Compared} {s t : Store}
open ForOf.Sparse (Literal width callsIn failure access)

open ForOf.Sparse (Aborted)
abbrev err := ForOf.Sparse.error

def install : Code Unit Objects.Object :=
  (create []).bind fun o => fetch (Objects.Arrays.lengthOf o) fun len =>
    fetch (Objects.Arrays.defineSlot o len.1 len.2 (indexKey 0) access) .done

theorem install_iff : Trace install () o () ↔ ForOf.Sparse.install = some o := by
  rw [Trace,trace_iff]
  change some (_,()) = some (o,()) ↔ some _ = some o
  rw [Option.some.injEq,Prod.mk.injEq,and_iff_left rfl,Option.some.injEq];rfl

def Failed (o : Objects.Object) :=
  Trace install () o () ∧ Trace (pull .direct o 0) (realm o) (.raised err) (failure o)

theorem failed_iff : Failed o ↔ Aborted o := by
  constructor
  · rintro ⟨built,tr⟩
    have put := install_iff.mp built
    obtain ⟨len,hit,_⟩ := ForOf.Sparse.installed put
    refine ⟨put,len,hit,pull_iff.mp tr,rfl,?_⟩
    intro answer state step
    exact unique (pull_iff.mpr (ForOf.Sparse.step_iff.mp step)) tr
  · rintro ⟨put,_,_,got,_⟩
    exact ⟨install_iff.mpr put,pull_iff.mpr got⟩

theorem accessor (built : Trace install () o ()) :
    Failed o ∧ (failure o).extra = [⟨3,receiver,[]⟩] ∧
      Trace (pull .keys o 0) (realm o) (.value (number 0)) (realm o) := by
  obtain ⟨raised,_,_,key⟩ := ForOf.Sparse.getter_difference (install_iff.mp built)
  exact ⟨⟨built,pull_iff.mpr raised⟩,rfl,pull_iff.mpr key⟩

end JsProof.Test262.ForOfArrayComposition
