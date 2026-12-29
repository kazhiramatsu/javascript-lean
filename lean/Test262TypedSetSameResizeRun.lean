import Test262TypedSetSameResizeDecide

/-!
Both transfers use the same two objects. The second resize operates on
the store actually produced by the first set. A caught resize error
skips the expected-array reassignment in the same try block.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSameResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Filled exactCell)
open ByteConversions (Column atIndex)
open DataViews (Bytes zeros)
open TypedSetCopy (Pair Contents slots load)
open TypedArrays.Transfer (Runs Copied remote rawOps rawCopy)
open Resizable (Block Resize)
open ForOf.Resize (scalar)
open TypedArrayResize (format)
open TypedSpan (Indexed)

def expected (previous : Column) (a : Attempt) (success : Bool) :=
  if success then a.expected else previous

def Passes (p : Program) (e : Element) (le : Bool) (b : Block) (grow : Bool) :=
  ∃ c, Round e le p.maximum b p.initial p.first.count grow c ∧
    Matches e le (result e c) (expected p.fallback p.first grow) ∧
    ∀ shrink, ∃ d, Round e le p.maximum (result e c)
      (resized e p.initial p.first.count grow) p.last.count shrink d ∧
      Matches e le (result e d) (expected (expected p.fallback p.first grow) p.last shrink)

def Denied (p : Program) (e : Element) (le : Bool) (b : Block) :=
  ∃ c, Round e le p.maximum b p.initial p.first.count false c ∧
    c = b ∧ FirstFailure e le (result e c) p.fallback

variable {p : Program} {e : Element} {le : Bool} {b : Block}

theorem passes (init : Image e le p.maximum b p.initial)
    (limits : Limits p) (vm : ValuesMatch p e) (grow : Bool)
    (fallback : grow = false → p.initial = p.fallback) : Passes p e le b grow := by
  obtain ⟨c,first⟩ := round init limits.max limits.small limits.room grow
  have eq : resized e p.initial p.first.count grow = expected p.fallback p.first grow := by
    cases grow
    · exact fallback rfl
    · exact vm.grown
  refine ⟨c,first,?_,?_⟩
  · rw [← eq]
    exact ⟨first.transfer.length,first.transfer.read⟩
  · intro shrink
    obtain ⟨d,last⟩ := round first.transfer.next limits.max
      (bounded limits.small (Nat.le_trans limits.room limits.max) e grow) limits.last shrink
    have final : resized e (resized e p.initial p.first.count grow) p.last.count shrink =
        expected (expected p.fallback p.first grow) p.last shrink := by
      cases shrink
      · exact eq
      · change fit (scalar e 0) (resized e p.initial p.first.count grow) p.last.count =
          p.last.expected
        cases grow
        · exact vm.short
        · rw [resized,ite_eq_left rfl,vm.grown]
          exact vm.clipped
    refine ⟨d,last,?_⟩
    rw [← final]
    exact ⟨last.transfer.length,last.transfer.read⟩

theorem first_mismatch (init : Image e le p.maximum b p.initial)
    (limits : Limits p) (bad : mixed p.initial p.fallback = true) :
    Denied p e le b ∧ ¬ Passes p e le b false := by
  obtain ⟨c,first⟩ := round init limits.max limits.small limits.room false
  have wrong : FirstFailure e le (result e c) p.fallback :=
    mismatch bad ⟨first.transfer.length,first.transfer.read⟩
  refine ⟨⟨c,first,first.resizedBlock.refused.1,wrong⟩,?_⟩
  intro accepted
  obtain ⟨d,other,matchFirst,_⟩ := accepted
  have eq := (Prod.mk.inj (first.resizedBlock.unique other.resizedBlock)).2
  rw [← eq] at matchFirst
  exact wrong.unequal matchFirst
end JsProof.Test262.TypedSetSameResize
