import ObjectEnumerate

/-!
Every normal completion ends in CreateArrayFromList, even when there
are no keys. For any method, the final result has the intrinsic prototype,
the array length descriptor and a fresh ordinary data property per element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Enumerate
open Values

variable {S : Type} {ops : Ops S} {h : Heap S} {phase : Phase} {out : Trace S}
  {api : Method} {receiver : Value} {i : ObjectId}

def ResultArray (ops : Ops S) (out : Trace S) (i : ObjectId) : Prop :=
  ∃ before xs prior, Created ops.factory before xs i out.heap ∧
    out.events = prior ++ [.array xs i]

theorem ResultArray.prepend (made : ResultArray ops out i) (front : List Event) :
    ResultArray ops (out.prepend front) i := by
  obtain ⟨before,xs,prior,array,last⟩ := made
  refine ⟨before,xs,front ++ prior,array,?_⟩
  rw [Trace.prepend]
  dsimp only
  rw [last,List.append_assoc]

theorem Executes.array (steps : Executes ops h phase out)
    (ok : out.result = .normal i) : ResultArray ops out i := by
  induction steps with
  | finish made =>
    cases ok
    exact ⟨_,_,[],created made,rfl⟩
  | pair _ _ ih | step _ _ ih => exact (ih ok).prepend _
  | thrown _ | failed _ => cases ok

theorem Enumerates.array (steps : Enumerates ops h api receiver out)
    (ok : out.result = .normal i) : ResultArray ops out i := Executes.array steps ok

theorem ResultArray.shape (made : ResultArray ops out i) :
    ∃ xs prior o, out.events = prior ++ [.array xs i] ∧
      out.heap.node i = some o ∧ o.prototype = ops.factory.prototype ∧
      Arrays.lengthOf o = some (xs.length,true) ∧ o.extensible = true ∧
      ∀ n, n < Arrays.maxLength → o.own (Assign.indexKey n) = (element xs n).map Descriptor.fresh := by
  obtain ⟨before,xs,prior,array,last⟩ := made
  obtain ⟨o,node,prototype,length,extensible⟩ := array.length
  refine ⟨xs,prior,o,last,node,prototype,length,extensible,?_⟩
  intro n small
  obtain ⟨obj,here,hit⟩ := array.index n small
  have eq := Option.some.inj (here.symm.trans node)
  subst obj
  exact hit
end JsProof.Objects.Enumerate
