import ObjectUpdateOrder
import ObjectCompoundProperty

/-!
Computed prefix and postfix references. Evaluate the index expression
before rejecting a nullish base, and convert its value only on GetValue.
A single retained key and receiver are used throughout.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Update.Property
open Values

open Compound.Property (Expression Hooks Raw Location Resolved Written)
variable {S : Type}

def actions (arith : Compound.Arithmetic S) (sum : Sum) (hooks : Hooks S) (strict : Bool)
    (base index : Expression S) : Actions S Raw Location where
  resolve := Compound.Property.resolve base index
  read := Compound.Property.read hooks
  arithmetic := arith
  sum := sum
  write := Compound.Property.write hooks strict

variable {arith : Compound.Arithmetic S} {sum : Sum} {hooks : Hooks S} {strict : Bool}
    {base index : Expression S} {h t u : Heap S} {op : Operation} {left raw error v : Value}

theorem index_first (got : base h = some (.normal left,t))
    (abrupt : index t = some (.throwValue error,u)) :
    run (actions arith sum hooks strict base index) op h = some (.throwValue error,u) :=
  run_iff.mpr (.thrown (Compound.Property.resolve_iff.mpr (.normal got (.thrown abrupt))))

theorem null_before_conversion (got : base h = some (.normal left,t))
    (done : index t = some (.normal raw,u)) (nullish : Lineage.Nullish left) :
    run (actions arith sum hooks strict base index) op h = some (.typeError,u) := by
  have resolved : Compound.Property.resolve base index h = some (.normal (left,raw),u) :=
    Compound.Property.resolve_iff.mpr (.normal got (.normal done rfl))
  refine run_iff.mpr (.normal resolved (.failed ?_))
  apply Compound.Property.read_iff.mpr
  rcases nullish with rfl | rfl <;> exact .failed rfl

theorem same_reference
    (ok : Executes (actions arith sum hooks strict base index) op h (.normal v,t)) :
    ∃ initial x rawName y obj boxed property keyed value read old converted new,
      base h = some (.normal initial,x) ∧
      index x = some (.normal rawName,y) ∧
      Lineage.coerce hooks.realm y initial = some (.normal obj,boxed) ∧
      Compound.Property.key hooks boxed rawName = some (.normal property,keyed) ∧
      Get hooks.calls keyed obj property initial keyed.nodes.length (.normal value,read) ∧
      Compound.Converted arith .sub read value (.normal old,converted) ∧
      adjust sum op.dir old = some new ∧
      Written hooks strict converted (initial,property) new (.normal (),t) ∧
      op.returned old new = v := by
  obtain ⟨rawRef,after,ref,before,u,old,w,new,lhs,get,conv,adj,set,eq⟩ := normal_iff.mp ok
  cases Compound.Property.resolve_iff.mp lhs with
  | normal baseHit next =>
    cases next with
    | normal indexHit done =>
      cases done
      obtain ⟨obj,boxed,property,keyed,box,key,owner,read⟩ := Compound.Property.getter get
      cases owner
      exact ⟨_,_,_,_,obj,boxed,property,keyed,before,u,old,w,new,baseHit,indexHit,box,key,read,
        conv,adj,Compound.Property.write_iff.mp set,eq⟩

end JsProof.Objects.Update.Property
