import Test262RegExpResultProbeVerify
import Test262RegExpShadow

/-! Project Object.defineProperty, Object.getOwnPropertyNames and
the actual array and object prototypes into the RegExp result realm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
set_option maxHeartbeats 1900000
namespace JsProof.Test262.RegExpResultProbe
open Objects
open Values (Text Datum)
open StringScripts (World State proto getter)
open RegExpMeasured (Literal evaluate Evaluated evaluated)
open TopLevel (Env)
open PrimitiveHome (key)

open RegExpMatch (Lookup Resolved resolved)
open RegExpSource (objectCtor)
open RegExpIterator (globalId functionPrototype)

def base := RegExpGroupView.initial
def defineId := base.nodes.length
def namesId := defineId+1

def initial : World :=
  let o := (base.node objectCtor).getD {}
  let o := o.put (key "prototype") (.data (.object 0) false false false)
  let o := o.put (key "defineProperty") (BoxedBrand.link defineId)
  let o := o.put (key "getOwnPropertyNames") (BoxedBrand.link namesId)
  let h := base.setNode objectCtor o
  let method := proto functionPrototype
  {h with nodes := h.nodes ++ [method,method]}

def objectPath (name : String) (id : ObjectId) : List Lookup :=
  [⟨globalId,key "Object",.object objectCtor⟩,⟨objectCtor,key name,.object id⟩]

def namesPath := objectPath "getOwnPropertyNames" namesId

inductive Site where
  | array | root
  deriving Lean.ToExpr

def Site.owner : Site → ObjectId
  | .array => RegExpSteps.ops.arrayPrototype
  | .root => 0

def Site.path (s : Site) := objectPath "defineProperty" defineId ++
  match s with
  | .array => RegExpShadow.arrayPath
  | .root => objectPath "prototype" 0

theorem resolved_paths :
    Resolved initial Site.array.path ∧ Resolved initial Site.root.path ∧
    Resolved initial namesPath ∧ Resolved initial RegExpShadow.objectPath ∧
    initial.node defineId = some (proto functionPrototype) ∧
    initial.node namesId = some (proto functionPrototype) :=
  ⟨resolved rfl,resolved rfl,resolved rfl,resolved rfl,rfl,rfl⟩

def zero := Objects.Value.primitive (.number .posZero)

def countFromZero (name : String) (h : World) : World :=
  {h with extra.locals := ⟨name,zero,true⟩ :: h.extra.locals}

def untouched (name : String) (h : World) :=
  h.extra.ticks.isEmpty && decide (h.extra.read name = some zero)

theorem untouched_ok (ok : untouched name h = true) :
    h.extra.ticks = [] ∧ h.extra.read name = some zero := by
  obtain ⟨empty,value⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,of_decide_eq_true value⟩
  cases eq : h.extra.ticks with
  | nil => rfl
  | cons => rw [eq] at empty;cases empty

end JsProof.Test262.RegExpResultProbe
