import Test262FunctionScriptLengthSyntax

/-! Ordinary identifier and member receivers versus evaluation of a factory call. Every call allocates a new declaration, even in mkfun().length. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionScriptLength
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (lengthKey infoName parent fresh capture)

def invoke (s : State) : Option (ObjectId × State) := do
  let ps ← s.factory
  let (i,t) := fresh s.heap (some "fun") "" ps
  return (i,{s with heap:=t})

def load (s : State) : Place → Option (ObjectId × State)
  | .prototype => some (parent,s)
  | .named x => do return (← s.ref x,s)
  | .invoke => invoke s

inductive Loaded (s : State) : Place → ObjectId → State → Prop where
  | proto : Loaded s .prototype parent s
  | localValue (hit : s.ref x = some i) : Loaded s (.named x) i s
  | factory (available : s.factory = some ps)
      (created : fresh s.heap (some "fun") "" ps = (i,t))
      (unique : s.heap.node i = none)
      (installed : t.node i = some (FunctionStorage.closure (some "fun") "" ps))
      (others : ∀ j o, s.heap.node j = some o → t.node j = some o) :
      Loaded s .invoke i {s with heap:=t}

theorem loaded {s p i t} (ok : load s p = some (i,t)) : Loaded s p i t := by
  cases p with
  | prototype => cases ok;exact .proto
  | named x =>
    obtain ⟨id,node,r⟩ := Assign.bind_some_iff.mp ok
    cases r
    exact .localValue node
  | invoke =>
    obtain ⟨ps,available,r⟩ := Assign.bind_some_iff.mp ok
    cases r
    obtain ⟨unique,installed,others⟩ :=
      FunctionStorage.allocated (h:=s.heap) (name:=some "fun") (inferred:="") (ps:=ps) rfl
    exact .factory available rfl unique installed others

def create (s : State) (x : Local) : Creation → Option (ObjectId × State)
  | .literal inner ps =>
    let (i,t) := fresh s.heap inner x.name ps
    some (i,{s with heap:=t})
  | .invoke => invoke s

inductive Created (s : State) (x : Local) : Creation → ObjectId → State → Prop where
  | literal (made : fresh s.heap inner x.name ps = (i,t))
      (unique : s.heap.node i = none)
      (installed : t.node i = some (FunctionStorage.closure inner x.name ps))
      (others : ∀ j o, s.heap.node j = some o → t.node j = some o) :
      Created s x (.literal inner ps) i {s with heap:=t}
  | factory (active : Loaded s .invoke i t) : Created s x .invoke i t

theorem created {s x c i t} (ok : create s x c = some (i,t)) : Created s x c i t := by
  cases c with
  | literal inner ps =>
    cases ok
    obtain ⟨unique,installed,others⟩ :=
      FunctionStorage.allocated (h:=s.heap) (name:=inner) (inferred:=x.name) (ps:=ps) rfl
    exact .literal rfl unique installed others
  | invoke => exact .factory (loaded ok)

end JsProof.Test262.FunctionScriptLength
