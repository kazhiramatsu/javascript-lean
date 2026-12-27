import Test262ObjectLineageRejected
import Test262PrimitiveConstructRun

/-!
Correspondence with the independent BigInt and Symbol constructor
profile. The two heaps use different addresses. Relate global names,
constructor and prototype observations through the same family.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLineage
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open PrimitiveHome (Family)

def brand : Family → Brand
  | .bigInt => .bigint
  | .symbol => .symbol

theorem agrees (h : World) (f : Family) :
    constructible h (.object (brand f).ctor) =
      Constructors.isConstructor (PrimitiveConstruct.capability (.intrinsic f)) ∧
    (constructible h (.object (brand f).ctor) = true ↔
      PrimitiveConstruct.HasConstruct (.intrinsic f)) := by
  have eq : constructible h (.object (brand f).ctor) =
      Constructors.isConstructor (PrimitiveConstruct.capability (.intrinsic f)) := by
    cases f <;> rfl
  exact ⟨eq,by rw [eq]; exact PrimitiveConstruct.capability_iff _⟩

theorem linked (f : Family) :
    PrimitiveHome.Linked .current f ∧
    builtin f.name = some (brand f).ctor ∧
    read initial (brand f).ctor (key "prototype") = some (.object (brand f).prototype) ∧
    read initial (brand f).prototype (key "constructor") = some (.object (brand f).ctor) ∧
    PrimitiveConstruct.Inherits f.ctor .function ∧
    Lineage.reflectGet initial (.object (brand f).ctor) =
      some (.normal (.object Brand.function.prototype),initial) := by
  refine ⟨PrimitiveHome.linked _ _,?_⟩
  cases f <;> exact ⟨rfl,rfl,rfl,PrimitiveConstruct.inherits_iff.mp rfl,rfl⟩

theorem before_conversion (f : Family) (convert : PrimitiveConstruct.Conversion)
    (h : World) (args : List V) (newTarget : ObjectId)
    (valid : constructible h (.object newTarget) = true) :
    PrimitiveConstruct.enter convert f (some newTarget) args ⟨h.nodes,()⟩ =
        (.error .typeError,⟨h.nodes,()⟩) ∧
    construct h (.object (brand f).ctor) (some (.object newTarget)) args =
      some (.typeError,h) := by
  refine ⟨PrimitiveConstruct.before_conversion _ _ _ _ _,construct_error_iff.mpr ⟨?_,rfl⟩⟩
  cases f <;> exact .builtinRejected rfl valid rfl

def probeTarget := generated initial (.ordinary [] [])

def probeAfter (f : Family) : World :=
  let (_,allocated) := probeTarget.2.allocate (Boxing.blank (brand f).prototype)
  (argumentsObject allocated []).2

-- The harness probe constructs an empty ordinary function. The supplied
-- constructor is used for its prototype. Its body never runs.
theorem agrees_helper (f : Family) :
    PrimitiveConstruct.helper f = true ∧ PrimitiveConstruct.Reflects f ∧
    construct probeTarget.2 probeTarget.1 (some (.object (brand f).ctor)) [] =
      some (.normal (.object probeTarget.2.nodes.length),probeAfter f) ∧
    probeTarget.2.node probeTarget.2.nodes.length = none ∧
    (probeAfter f).node probeTarget.2.nodes.length = some (Boxing.blank (brand f).prototype) ∧
    Lineage.reflectGet (probeAfter f) (.object probeTarget.2.nodes.length) =
      some (.normal (.object (brand f).prototype),probeAfter f) := by
  have reflection := PrimitiveConstruct.reflects f
  refine ⟨PrimitiveConstruct.helper_iff.mpr ⟨reflection,rfl⟩,reflection,?_⟩
  cases f <;> exact ⟨rfl,rfl,rfl,rfl⟩
end JsProof.Test262.ObjectLineage
