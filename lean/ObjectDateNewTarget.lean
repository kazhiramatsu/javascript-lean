import ObjectDateArgumentValue
import ObjectConstructorRealm
import ObjectReflectConstruct
import ObjectDenseApply

/-!
Date construction with a distinct NewTarget and one Number.
The object heap used by Reflect.construct is projected from the
extended world, which also records the new [[DateValue]] slot.
The ordinary prototype lookup in this fragment returns without
changing the heap. Other outcomes are outside this constructor proof.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Objects.Dates.NewTarget
open ConstructorRealm (Ops Default instanceObject)
open ArrayCallback.Dense (base buffer)
open Values (Number)
variable {S : Type}

def create (ops : Ops S) (fallback : Default) (w : World S)
    (n : ObjectId) (x : Number) : Option (ObjectId × World S) := do
  let e := TimeClip.run x
  let (.normal p,t) ← ConstructorRealm.read ops n fallback w.heap | none
  return (t.nodes.length,({w with heap := t} : World S).push (instanceObject p) (some e))

def build (ops : Ops S) (fallback : Default) (w : World S) (date : ObjectId) :
    BoundForward.Build S := fun h target xs n => do
  guard (decide (target = date))
  let [.primitive (.number x)] := xs | none
  let (i,u) ← create ops fallback {w with heap := h} n x
  return (.normal i,u.heap)

structure Created (ops : Ops S) (fallback : Default) (w : World S)
    (n : ObjectId) (x : Number) (p i : ObjectId) (e : Epoch) (t : World S) : Prop where
  clipped : TimeClip.Clips x e
  valid : e.Valid
  selected : ConstructorRealm.Read ops n fallback w.heap (.normal p,w.heap)
  ran : create ops fallback w n x = some (i,t)
  fresh : w.heap.node i = none
  node : t.heap.node i = some (instanceObject p)
  slot : t.internal i = some e
  keep : w.extendsHeap t

variable {ops : Ops S} {fallback : Default} {w t : World S}
  {date n p i j : ObjectId} {x : Number} {e : Epoch}

theorem created (clipped : TimeClip.run x = e)
    (selected : ConstructorRealm.Read ops n fallback w.heap (.normal p,w.heap)) :
    Created ops fallback w n x p w.heap.nodes.length e
      (w.push (instanceObject p) (some e)) := by
  subst e
  obtain ⟨absent,placed,slot,pres⟩ := w.pushed (instanceObject p) (some (TimeClip.run x))
  refine ⟨TimeClip.clips _,TimeClip.valid _,selected,?_,absent,placed,slot,pres⟩
  rw [create,ConstructorRealm.read_iff.mpr selected]
  rfl

theorem reflected {enabled : Reflection.Construct.Enabled S} {proto}
    (pair : Reflection.Construct.select enabled w.heap (.object date) (some (.object n)) = some (date,n))
    (source : w.heap.node j = some (buffer proto [.primitive (.number x)]))
    (made : Created ops fallback w n x p i e t) :
    Reflection.Construct.run enabled (base ops.calls) 1 (build ops fallback w date)
      w.heap (.object date) (.object j) (some (.object n)) = some (.normal (.object i),t.heap) := by
  have args := FunctionDispatch.DenseApply.collected ops.calls source (by
    change 1 ≤ Arrays.maxLength
    decide)
  refine (Reflection.Construct.collected pair args (build ops fallback w date)).trans ?_
  have done : build ops fallback w date w.heap date [.primitive (.number x)] n =
      some (.normal i,t.heap) := by
    simp only [build,decide_true,guard,ite_eq_left]
    change (do
      let (k,u) ← create ops fallback w n x
      pure (Objects.Completion.normal k,u.heap)) = some (.normal i,t.heap)
    rw [made.ran]
    rfl
  rw [done]
  rfl

end JsProof.Objects.Dates.NewTarget
