import Test262RegExpExecOrderExecute
import ObjectApplyArguments

/-! Function.prototype.apply reads a one-element ordinary array with
the original argument. The input object is converted inside exec. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpExecOrder
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringMatchIterator (ctor builtinExec)
open RegExpInstanceStorage (Active natValue)
open RegExpExecMatrix (Signed mark marked boolean)
open RegExpClosures (localVar)
open Objects.FunctionDispatch.Effects (provide Collected collected_iff applyWith)

def array (v : Objects.Value) : Object :=
  (Arrays.literal (some 1) [some v]).getD {}

theorem singleton (v : Objects.Value) :
    Arrays.literal (some 1) [some v] = some (array v) := rfl

def enabled (_ : World) (i : ObjectId) := decide (i = builtinExec)

def arguments (s : Frame) (a : Active) (v : Objects.Value) : Option (Outcome State Objects.Value) := do
  let i := s.heap.nodes.length
  let t := (s.heap.allocate (array v)).2
  if resolve t [execAt a.id,applyPath] then
    let (.normal [arg],u) ← provide RegExpDuckApply.ops 1 t i | none
    if arg = v then call s.hooks a u builtinExec (.object a.id) [arg] else none
  else none

def Applied (s : Frame) (a : Active) (v : Objects.Value) (out : Outcome State Objects.Value) :=
  ∃ i t u, Arrays.literal (some 1) [some v] = some (array v) ∧
    s.heap.allocate (array v) = (i,t) ∧ s.heap.node i = none ∧ t.node i = some (array v) ∧
    Resolved t [execAt a.id,applyPath] ∧
    Collected RegExpDuckApply.ops t i 1 [v] u ∧
    applyWith .function enabled RegExpDuckApply.ops 1 (call s.hooks a) t (.object builtinExec)
      (.object a.id) (.object i) = some out ∧ Presented s.hooks a u v out

theorem applied (ok : arguments s a v = some out) : Applied s a v out := by
  unfold arguments at ok
  dsimp only at ok
  split at ok
  next path =>
    obtain ⟨_,list,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next arg u =>
      split at rest
      next same =>
        subst arg
        have steps := collected_iff.mp list
        refine ⟨_,(s.heap.allocate (array v)).2,u,singleton v,rfl,s.heap.allocate_fresh (array v),s.heap.node_allocate _,
          resolved path,steps,?_,presented.mp rest⟩
        have on : enabled (s.heap.allocate (array v)).2 builtinExec = true := decide_eq_true rfl
        rw [steps.call on]
        exact rest
      next => cases rest
    next => cases rest
  next => cases ok

theorem Applied.origin (hit : Applied s a v (.normal (.object j),h)) :
    RegExpArrayResult.Origin 1 j h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,run⟩ := hit
  exact array_origin run

end JsProof.Test262.RegExpExecOrder
