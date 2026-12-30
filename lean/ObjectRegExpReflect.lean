import ObjectRegExpNewTarget
import ObjectReflectConstruct

/-! Pair the slot-preserving computation with Reflect.construct.
Both constructors must be recognized before reading the argument
array. A successful run exposes the exact heap after collecting it. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpReflect
open Values (Text)
open RegExpRecompile (Memory Runtime)
open RegExpInstantiate (instantiate Instantiated instantiated)
open RegExpConstructor (Ops)
variable {α S : Type}
open FunctionDispatch.Effects (provide Collected collected_iff)
open Reflection.Construct (Enabled select collected)

structure Context (α S : Type) where
  constructors : Enabled S
  arrayOps : ArraySearch.Ops S
  budget : Nat
  ops : Ops S
  rt : Runtime α S
  slots : ObjectId → Option (RegExpRecompile.Slots α)

def build (c : Context α S) : BoundForward.Build S := fun h target args newTarget => do
  if target = c.ops.ctor then
    let [.object old,f] := args | none
    let (.returned i,t) ← copy c.ops c.rt ⟨h,c.slots⟩ old f newTarget | none
    return (.normal i,t.heap)
  else none

def run (c : Context α S) (h : Heap S) (j n old : ObjectId) (f : Value) := do
  if select c.constructors h (.object c.ops.ctor) (some (.object n)) = some (c.ops.ctor,n) then
    let (.normal xs,t) ← provide c.arrayOps c.budget h j | none
    if xs = [Value.object old,f] then copy c.ops c.rt ⟨t,c.slots⟩ old f n else none
  else none

def Reflects (c : Context α S) (h : Heap S) (j n old : ObjectId) (f : Value)
    (i : ObjectId) (m : Memory α S) :=
  ∃ t, select c.constructors h (.object c.ops.ctor) (some (.object n)) = some (c.ops.ctor,n) ∧
    Collected c.arrayOps h j c.budget [.object old,f] t ∧
    Copied c.ops c.rt ⟨t,c.slots⟩ old f n (.returned i,m) ∧
    Reflection.Construct.run c.constructors c.arrayOps c.budget (build c)
      h (.object c.ops.ctor) (.object j) (some (.object n)) =
        some (.normal (.object i),m.heap)

theorem reflects (ok : run c h j n old f = some (.returned i,m)) :
    Reflects c h j n old f i m := by
  unfold run at ok
  split at ok
  next both =>
    obtain ⟨_,read,k⟩ := Assign.bind_some_iff.mp ok
    split at k
    next xs t =>
      split at k
      next eq =>
        subst xs
        have list := collected_iff.mp read
        refine ⟨t,both,list,copied k,?_⟩
        rw [collected both list,build,ite_eq_left rfl]
        rw [k]
        rfl
      next => cases k
    next => cases k
  next => cases ok

end JsProof.Objects.RegExpReflect
