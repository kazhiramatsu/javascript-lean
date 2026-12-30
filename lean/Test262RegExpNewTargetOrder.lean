import Test262RegExpNewTargetBuild
import Test262RegExpTextCollectSpecies

/-! The reflective call is justified by the shared argument-list
and constructor machines. The checked path requires exactly the two
pre-existing references in their original order and the post-read heap. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpNewTarget
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open StringScripts (World State proto getter)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor)
open PrimitiveHome (key)
open RegExpTemplate (text)
open RegExpSymbolCall (binding)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpLiveCursor (place Placed placed)
open RegExpCursorStore (declare declared flagValue)
open RegExpRecompile (Machine runtime Parsed)
open BoxedBrand (link)
open Objects.FunctionDispatch.Effects (provide Collected collected_iff)

def enabled (x : Site) : Reflection.Construct.Enabled State := fun _ i =>
  if i = ctor then true
  else if i = x.bound then (ClassDefinition.Callable.bound .ordinary).constructor
  else decide (i = x.target)

def context (p : Program) (x : Site) : RegExpReflect.Context RegExpCell.Rule State :=
  ⟨enabled x,RegExpTextCollect.searchOps,2,ops p x,runtime,x.slots p⟩

def request (x : Site) (h : World) :=
  provide RegExpTextCollect.searchOps 2 h x.args

def invoke (p : Program) (x : Site) (h : World) : Option (ObjectId × Machine) := do
  let (.normal xs,t) ← request x h | none
  guard (decide (xs = [Objects.Value.object x.old,.object x.flags]))
  let (.returned i,m) ← build p x t | none
  return (i,m)

def Invoked (p : Program) (x : Site) (h : World) (i : ObjectId) (m : Machine) :=
  RegExpReflect.Reflects (context p x) h x.args x.bound x.old (.object x.flags) i m ∧
  ∃ t, Collected RegExpTextCollect.searchOps h x.args 2 [.object x.old,.object x.flags] t ∧
    Ordered p x t (.returned i,m)

theorem enabled_pair (x : Site) (h : World) :
    Reflection.Construct.select (enabled x) h (.object ctor) (some (.object x.bound)) =
      some (ctor,x.bound) := by
  have bound : enabled x h x.bound = true := by
    rw [enabled,ite_eq_left (show x.bound = x.bound from rfl)]
    split <;> rfl
  have b : guard (enabled x h x.bound = true) = some () := by rw [bound];rfl
  exact Assign.bind_some_iff.mpr ⟨_,b,rfl⟩

theorem invoked (ok : invoke p x h = some (i,m)) : Invoked p x h i m := by
  obtain ⟨_,a,b⟩ := Assign.bind_some_iff.mp ok
  split at b
  next xs t =>
    obtain ⟨_,c,d⟩ := Assign.bind_some_iff.mp b
    obtain rfl := of_decide_eq_true (GeneratorMeta.guarded c)
    obtain ⟨_,e,f⟩ := Assign.bind_some_iff.mp d
    split at f
    next =>
      cases f
      obtain ⟨ord,result⟩ := built e
      refine ⟨RegExpReflect.reflects ?_,t,collected_iff.mp a,ord⟩
      have paired : Reflection.Construct.select (context p x).constructors h
          (.object (context p x).ops.ctor) (some (.object x.bound)) =
          some ((context p x).ops.ctor,x.bound) := enabled_pair x h
      rw [RegExpReflect.run,ite_eq_left paired]
      refine Assign.bind_some_iff.mpr ⟨_,a,?_⟩
      simp only [↓reduceIte]
      exact result
    next => cases f
  next => cases b

end JsProof.Test262.RegExpNewTarget
