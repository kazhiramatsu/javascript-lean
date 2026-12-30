import Test262RegExpDuckRealm
import ObjectCreate

/-! The derived constructor returns an object explicitly. No initialized
this binding is required. The wrapped RegExp has its own internal slots.
The descriptors passed to Object.create are ordinary fresh data objects. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.RegExpDuck
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open StringMatchIterator (ctor builtinExec)
open RegExpIterator (symbolId globalId functionPrototype)
open RegExpExec (lastKey execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpCopy (Pair Request copied Cloned cloned)
open RegExpExecMatrix (Signed Hook operations)
open PrimitiveHome (key)
open BoxedBrand (link)

def hooks : Objects.Properties.Hooks State := ⟨StringScripts.getter,fun _ _ => false⟩

def field (name : String) (v : Objects.Value) := (key name,Descriptor.fresh v)
def wrapped (j : ObjectId) := proto 0 [field "value" (.object j)]
def writable := proto 0 [
  field "value" (.primitive (.number .posZero)),field "writable" (.primitive (.flag true)),
  field "enumerable" (.primitive (.flag false)),field "configurable" (.primitive (.flag false))]
def properties (a b : ObjectId) :=
  proto 0 [(holderKey,.fresh (.object a)),(lastKey,.fresh (.object b))]

def descriptors (h : World) (j : ObjectId) :=
  let (a,t) := h.allocate (wrapped j)
  let (b,u) := t.allocate writable
  u.allocate (properties a b)

def wrapper (j : ObjectId) := proto classProto [
  (holderKey,.data (.object j) false false false),
  (lastKey,.data (.primitive (.number .posZero)) true false false)]

structure Instance where
  pair : Pair
  id : ObjectId
  heap : World
  duck : Bool

def construct (flags duck : Bool) (request : Request) : Option Instance := do
  let a ← copied ⟨initial flags,{}⟩ request
  if duck then
    if resolve a.intermediate.heap createPaths then
      let (k,t) := descriptors a.final.heap a.j
      let (.normal (.object i),u) ← Objects.Creation.run hooks t (some classProto) (some k) | none
      if i ≠ a.j ∧ u.node i = some (wrapper a.j) ∧ u.node a.j = some StringFlags.literal then
        return ⟨a,i,u,true⟩
      else none
    else none
  else return ⟨a,a.j,a.final.heap,false⟩

inductive Constructed (flags : Bool) (request : Request) : Bool → Instance → Prop where
  | direct : Cloned ⟨initial flags,{}⟩ request a →
      Constructed flags request false ⟨a,a.j,a.final.heap,false⟩
  | derived : Cloned ⟨initial flags,{}⟩ request a →
      Resolved a.intermediate.heap createPaths →
      descriptors a.final.heap a.j = (k,t) →
      Objects.Creation.Creates hooks t (some classProto) (some k) (.normal (.object i),u) →
      i ≠ a.j → u.node i = some (wrapper a.j) → u.node a.j = some StringFlags.literal →
      Constructed flags request true ⟨a,i,u,true⟩

theorem constructed (ok : construct flags duck request = some x) :
    Constructed flags request duck x := by
  obtain ⟨a,pair,rest⟩ := Assign.bind_some_iff.mp ok
  cases duck with
  | false => cases rest; exact .direct (cloned pair)
  | true =>
    rw [ite_eq_left (show true = true from rfl)] at rest
    split at rest
    next valid =>
      obtain ⟨⟨c,u⟩,made,done⟩ := Assign.bind_some_iff.mp rest
      cases c with
      | normal v =>
        cases v with
        | object i =>
          change (if i ≠ a.j ∧ u.node i = some (wrapper a.j) ∧ u.node a.j = some StringFlags.literal
            then some _ else none) = _ at done
          split at done
          next hit =>
            cases done
            exact .derived (cloned pair) (resolved valid) rfl
              (Objects.Creation.run_iff.mp made) hit.1 hit.2.1 hit.2.2
          next => cases done
        | _ => cases done
      | _ => cases done
    next => cases rest

end JsProof.Test262.RegExpDuck
