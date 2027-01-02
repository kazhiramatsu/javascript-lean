import FlowTypedOwnKeysWrites
import FlowTypedOwnArray
import FlowTypedSetSlotsGetter

/-! Property definitions for hidden keys are distinct from ordinary
writes. Reflection includes both non-enumerable strings and symbols. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeysComposition
open TypedOwnKeys
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Family)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {f : Factory} {s : Style}
  {family : Family} {le : Bool} {p : TypedOwnKeys.Program}
open TypedArrayOrdinary (start)
open Objects.TypedArrays.Keys (Ordinary)
open TypedArrayIndex (Classified)
open TypedSetSlotsComposition (put_iff)
open Flow.TypedOwn (Listed listed_iff Reflected reflected_iff)
open GeneratorMeta (key)

def Installed (s : Style) :=
  if s = .hidden then
    Trace (TypedSetSlotsComposition.put first hiddenFields) (subject .bare) () middle ∧
    Trace (TypedSetSlotsComposition.put (key "test262") hiddenFields) middle () (subject s)
  else Changes (initial s) (written s) ((initial s).setNode 0 (subject s))

theorem installed_iff : Installed s ↔ Effects s := by
  unfold Installed Effects
  by_cases hide : s = .hidden
  · rw [ite_eq_left hide,ite_eq_left hide]
    exact and_congr put_iff put_iff
  · rw [ite_eq_right hide,ite_eq_right hide]
    exact changes_iff

def Setup (s : Style) :=
  Changes start (prefixWrites s) (initial s) ∧
  (initial s).node 2 = some (owner s) ∧
  (initial s).node 0 = some (subject .bare) ∧ Installed s ∧
  Ordinary (subject s) ∧
  (∀ k ∈ (subject s).creationOrder, Classified k .ordinary) ∧
  (subject s).Unique

theorem setup_iff : Setup s ↔ Native s :=
  ⟨fun ⟨r,o,z,u,n,c,d⟩ => ⟨changes_iff.mp r,o,z,installed_iff.mp u,n,c,d⟩,
    fun ok => ⟨changes_iff.mpr ok.started,ok.parent,ok.initial,installed_iff.mpr ok.writes,
      ok.names,ok.classified,ok.unique⟩⟩

def Enumeration (w : Witness) (s : Style) (expected : List Objects.Key) :=
  Setup s ∧ Listed w (subject s) expected ∧ expected.Nodup ∧
    ∀ proto, Reflected w (subject s) proto

theorem enumeration_iff {xs : List Objects.Key} : Enumeration w s xs ↔ Returned w s xs :=
  ⟨fun ⟨made,seen,u,a⟩ => ⟨setup_iff.mp made,listed_iff.mp seen,u,
      fun proto => reflected_iff.mp (a proto)⟩,
    fun ok => ⟨setup_iff.mpr ok.writes,listed_iff.mpr ok.ordered,ok.distinct,
      fun proto => reflected_iff.mpr (ok.array proto)⟩⟩

end JsProof.Test262.TypedOwnKeysComposition
