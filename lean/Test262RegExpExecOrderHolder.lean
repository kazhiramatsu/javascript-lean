import Test262RegExpExecOrderState

/-! The valueOf and toString functions are ordinary own data.
A non-callable pair has two different, freshly allocated values. -/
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
open Conversion (toStringKey valueOfKey)

def Body.descriptor (f : ObjectId) : Body → Object
  | .result _ => proto 0 [(toStringKey,.fresh (.object f))]
  | .signal _ _ => proto 0 [(toStringKey,.fresh (.primitive .null)),(valueOfKey,.fresh (.object f))]
  | _ => proto 0 [(valueOfKey,.fresh (.object f))]

def install (s : Frame) (b : Body) : ObjectId × Frame :=
  let (f,h) := s.heap.allocate (proto functionPrototype)
  let (i,t) := h.allocate (b.descriptor f)
  (i,{s with heap := t, hooks := ⟨i,f,b⟩ :: s.hooks})

def Installed (s : Frame) (b : Body) (i : ObjectId) (t : Frame) :=
  ∃ f h, s.heap.allocate (proto functionPrototype) = (f,h) ∧
    h.allocate (b.descriptor f) = (i,t.heap) ∧
    t = {s with heap := t.heap, hooks := ⟨i,f,b⟩ :: s.hooks} ∧
    s.heap.node f = none ∧ h.node i = none ∧ t.heap.node i = some (b.descriptor f)

theorem installed_body (s : Frame) (b : Body) :
    Installed s b (install s b).1 (install s b).2 :=
  ⟨_,_,rfl,rfl,rfl,s.heap.allocate_fresh (proto functionPrototype),
    ((s.heap.allocate (proto functionPrototype)).2.allocate_fresh (b.descriptor s.heap.nodes.length)),
    ((s.heap.allocate (proto functionPrototype)).2.node_allocate _)⟩

def blocked (s : Frame) : ObjectId × Frame :=
  let (v,h) := s.heap.allocate (proto 0)
  let (toS,t) := h.allocate (proto 0)
  let (i,u) := t.allocate (proto 0 [(valueOfKey,.fresh (.object v)),(toStringKey,.fresh (.object toS))])
  (i,{s with heap := u})

def remember (s : Frame) (b : Body) :=
  let (i,t) := install s b
  {t with saved := some i}

end JsProof.Test262.RegExpExecOrder
