import Test262StringReplaceThisBody
import Test262GeneratorMetaRealm

/-! Allocate the anonymous function and its prototype after the
literal. Dispatch by the function object identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringReplaceThis
open Objects
open Values (Text Datum)
open StringScripts (World State operations)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open StringPatternBorrow (initial)

open StringPatternReplace (Ops)

def functionNode (i : ObjectId) := GeneratorMeta.fn functionPrototype "" 0
  [GeneratorMeta.link (i+1) true]

def prototypeNode (i : ObjectId) :=
  StringScripts.proto 0 [(key "constructor",BoxedBrand.link i)]

def allocate (h : World) : ObjectId × World :=
  let i := h.nodes.length
  (i,((h.allocate (functionNode i)).2.allocate (prototypeNode i)).2)

def Allocated (h : World) (i : ObjectId) (t : World) :=
  h.node i = none ∧ t.node i = some (functionNode i) ∧ t.node (i+1) = some (prototypeNode i)

theorem allocated (h : World) : Allocated h (allocate h).1 (allocate h).2 := by
  let fn := functionNode h.nodes.length
  let obj := prototypeNode h.nodes.length
  refine ⟨h.allocate_fresh fn,Heap.allocate_preserves (h.node_allocate fn) obj,?_⟩
  change ((h.allocate fn).2.allocate obj).2.node (h.nodes.length+1) = _
  have size : (h.allocate fn).2.nodes.length = h.nodes.length + 1 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  rw [← size]
  exact (h.allocate fn).2.node_allocate obj

def extend (old : Ops) (fn : ObjectId) (name : String) (b : Body) : Ops :=
  let base := old.exec.strings.conversion
  {old with
    exec.strings.conversion.callable := fun h f =>
      if f = .object fn then decide (h.node fn = some (functionNode fn)) else base.callable h f
    exec.strings.conversion.call := fun h f self args =>
      if f = .object fn then
        if h.node fn = some (functionNode fn) then applyBody name b h self else none
      else base.call h f self args}

theorem callable {h : World} (old : Ops) (name : String) (b : Body) (held : h.node fn = some (functionNode fn)) :
    RegExpReplace.callable (extend old fn name b) h (.object fn) = true := by
  change (if (Objects.Value.object fn) = .object fn then decide (h.node fn = some (functionNode fn))
    else old.exec.strings.conversion.callable h (.object fn)) = true
  rw [ite_eq_left rfl,decide_eq_true held]

theorem entered {h : World} (old : Ops) (name : String) (b : Body) (held : h.node fn = some (functionNode fn)) :
    (extend old fn name b).exec.strings.conversion.call h (.object fn) self args =
      applyBody name b h self := by
  dsimp only [extend]
  rw [ite_eq_left rfl,ite_eq_left held]

theorem fallback (old : Ops) (fn : ObjectId) (name : String) (b : Body) (h : World) (other : f ≠ .object fn) :
    RegExpReplace.callable (extend old fn name b) h f = RegExpReplace.callable old h f ∧
    ∀ self args, (extend old fn name b).exec.strings.conversion.call h f self args =
      old.exec.strings.conversion.call h f self args := by
  dsimp only [RegExpReplace.callable,extend]
  exact ⟨ite_eq_right other,fun _ _ => ite_eq_right other⟩

end JsProof.Test262.StringReplaceThis
