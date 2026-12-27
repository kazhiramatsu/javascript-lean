import ObjectDeleteOperator
import ObjectAssignmentSuper

/-!
A super reference captures the current receiver first, then the raw
key and the current home prototype. Even a null super base is rejected
by delete before boxing and key conversion.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Deletion
open Values

open Compound (chain)
open Compound.Property (Expression)
variable {S E : Type}

def superRef (home : ObjectId) (receiver index : Expression S) : Evaluation S E := fun h =>
  chain (receiver h) fun self t =>
    chain (Assignment.Super.resolve home index t) fun raw u =>
      some (.normal (.inherited raw.1 raw.2 self),u)

variable {hooks : Hooks S E} {strict : Bool} {home : ObjectId}
  {receiver index : Expression S} {h t u : Heap S} {self e raw : Value} {o : Object}

theorem uninitialized (failure : receiver h = some (.throwValue e,t)) :
    run hooks strict (superRef home receiver index) h = some (.throwValue e,t) := by
  rw [run,superRef,failure];rfl

theorem computed_failure (bound : receiver h = some (.normal self,t))
    (failed : index t = some (.throwValue e,u)) :
    run hooks strict (superRef home receiver index) h = some (.throwValue e,u) := by
  have result : Assignment.Super.resolve home index t = some (.throwValue e,u) := by
    rw [Assignment.Super.resolve,failed]
    rfl
  rw [run,superRef,bound]
  change chain (chain (Assignment.Super.resolve home index t) _) _ = _
  rw [result];rfl

theorem before_conversion (bound : receiver h = some (.normal self,t))
    (evaluated : index t = some (.normal raw,u)) (found : u.node home = some o) :
    run hooks strict (superRef home receiver index) h =
      some (.throwValue (hooks.referenceError u).1,(hooks.referenceError u).2) := by
  have result := Assignment.Super.resolved.mpr ⟨_,_,evaluated,found,rfl⟩
  rw [run,superRef,bound]
  change chain (chain (Assignment.Super.resolve home index t) _) _ = _
  rw [result];rfl

theorem normal_super {base : Value} :
    superRef (E := E) home receiver index h = some (.normal (.inherited base raw self),u) ↔
      ∃ middle o, receiver h = some (.normal self,middle) ∧
        index middle = some (.normal raw,u) ∧ u.node home = some o ∧
        base = Prototypes.encode o.prototype := by
  unfold superRef chain
  constructor
  · intro ok
    obtain ⟨⟨status,t⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
    cases status <;> try cases ok
    obtain ⟨⟨result,_⟩,second,done⟩ := Assign.bind_some_iff.mp ok
    cases result <;> try cases done
    obtain ⟨_,_,idx,node,rfl⟩ := Assignment.Super.resolved.mp second
    exact ⟨_,_,first,idx,node,rfl⟩
  · rintro ⟨_,_,first,idx,node,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨_,first,Assign.bind_some_iff.mpr
      ⟨_,Assignment.Super.resolved.mpr ⟨_,_,idx,node,rfl⟩,rfl⟩⟩

end JsProof.Objects.Deletion
