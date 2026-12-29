import Test262IteratorSurfaceView

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorSurface
open Objects
open IteratorPlan (iterCtor)
open IteratorShape (derive construct instanceOf)

def target (isNew : Bool) : Option ObjectId :=
  if isNew then some iterCtor else none

theorem direct_error (isNew : Bool) :
    construct intrinsic (target isNew) = some (.typeError,intrinsic) := by
  cases isNew with
  | false => exact (IteratorShape.active_function intrinsic).1
  | true => exact (IteratorShape.active_function intrinsic).2

def derived (expected : Bool) : Option IteratorTrace.Memory := do
  let (cls,t) ← derive intrinsic
  instanceOf t cls false expected

def Derived (expected : Bool) : Prop :=
  ∃ cls t i u p,
    IteratorShape.Derived intrinsic cls t ∧
    construct t (some cls) = some (.normal (.object i),u) ∧
    cls ≠ iterCtor ∧ t.node i = none ∧
    Read iterCtor (BoundInvocation.key "prototype") (.object IteratorPlan.iterProto) ∧
    Get inert u iterCtor (BoundInvocation.key "prototype") (.object iterCtor) u.nodes.length
      (.normal (.object p),u) ∧
    (expected = true ↔ Reach u i p)

theorem derived_instance {b t} (ok : derived b = some t) : Derived b := by
  obtain ⟨⟨cls,h⟩,made,seen⟩ := (Assign.bind_some_iff
    (x := derive intrinsic) (f := fun p : ObjectId × IteratorTrace.Memory => match p with | (j,u) => instanceOf u j false b) (v := t)).mp ok
  obtain ⟨i,built,hit⟩ := (IteratorShape.instance_iff (h := h) (cls := cls) (own := false) (expected := b) (t := t)).mp seen
  obtain ⟨nt,_,eq,diff,_,fresh,_⟩ := IteratorShape.fresh built
  cases eq
  obtain ⟨p,get,chain⟩ := (IteratorShape.instance_path (h := t) (ctor := iterCtor) (i := i) (b := b)) hit
  exact ⟨cls,h,i,t,p,IteratorShape.derived_iff.mp made,built,diff,fresh,
    roots.2.2.1,get inert,chain⟩

theorem subclass : Derived true := by
  have yes : (derived true).isSome = true := rfl
  cases done : derived true with
  | none => rw [done] at yes; cases yes
  | some t => exact derived_instance done

end JsProof.Test262.IteratorSurface
