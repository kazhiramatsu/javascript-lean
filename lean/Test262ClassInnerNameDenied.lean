import Test262ClassInnerNameLayout

/-!
If these bodies are entered, all eight would reject a write to the captured name. The actual scripts enter seven. The method on the named expression is never invoked. See the separate EvaluateNew path in Test262ClassInnerNameTrace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassInnerName
open JsProof.Objects
open JsProof.Values (Datum)
open GeneratorMeta (V key num fn)
open FunctionNew (Store deny)
open TargetSuper (fresh origin proto constructor)
open TopLevel (varProperty)
open CallTarget (global root initial read)

namespace Assignment

def value := Datum.number (.ofNat 42)

def put (f : Form) (h : Store) : Option (Outcome Unit V) := do
  let (.typeError,_) ← (writer value).invoke (env f) | none
  pure (.typeError,h)

theorem refused (f : Form) (h : Store) :
    put f h = some (.typeError,h) ∧
    (writer value).invoke (env f) = some (.typeError,env f) ∧
    reader.invoke (env f) = some (.value .constructor,env f) :=
  ⟨rfl,(immutable f value).2,(immutable f value).1⟩

def single : Site → Object
  | .ctor => baseProto
  | .method => withM
  | .getter => baseProto.put x (.accessor (some 8) none false true)
  | .setter => baseProto.put x (.accessor none (some 8) false true)

def clean : Site → Store
  | .ctor => shell root
  | .method => ((shell root).allocate (fn 1 "m" 0)).2.setNode 6 (single .method)
  | .getter => ((shell root).allocate (fn 1 "get x" 0)).2.setNode 6 (single .getter)
  | .setter => ((shell root).allocate (fn 1 "set x" 1)).2.setNode 6 (single .setter)

def use (f : Form) : FunctionNew.Base.Body Unit := fun _ => put f

def call (f : Form) (expected : List V) : Calls Unit := fun id receiver args h =>
  if id = 8 ∧ receiver = Objects.Value.object 9 ∧ args = expected then
    (put f h).getD (.throwValue .undef,h)
  else (.throwValue .undef,h)

def made (s : Site) := allocated (clean s)
def localId : Site → ObjectId
  | .ctor => 8
  | _ => 9

def Operation (f : Form) (s : Site) : Prop :=
  let h := clean s
  let t := made s
  let self := Objects.Value.object 9
  match s with
  | .ctor =>
    FunctionNew.Base.Constructed deny (use f) 0 7 h.nodes.length h (.typeError,t)
  | .method =>
    FunctionNew.Base.Constructed deny FunctionNew.noop 0 7 h.nodes.length h (.normal self,t) ∧
    Get deny t 9 m self 2 (.normal (.object 8),t) ∧
    call f [] 8 self [] t = (.typeError,t)
  | .getter =>
    FunctionNew.Base.Constructed deny FunctionNew.noop 0 7 h.nodes.length h (.normal self,t) ∧
    Get (call f []) t 9 x self 2 (.typeError,t)
  | .setter =>
    FunctionNew.Base.Constructed deny FunctionNew.noop 0 7 h.nodes.length h (.normal self,t) ∧
    Set (call f [num 15]) t 9 x (num 15) self 2 (.typeError,t)

structure Rejected (f : Form) (s : Site) : Prop where
  lookup : (clean s).node 6 = some (single s)
  ctor : (clean s).node 7 = some (constructor "C" 0 1 6)
  object : (made s).node (localId s) = some freshObject
  executed : Operation f s
  raised : (writer value).invoke (env f) = some (.typeError,env f)
  unchanged : reader.invoke (env f) = some (.value .constructor,env f)

theorem if_invoked (f : Form) (s : Site) : Rejected f s := by
  have h := immutable f value
  cases s with
  | ctor => exact ⟨rfl,rfl,rfl,FunctionNew.Base.construct_iff.mp rfl,h.2,h.1⟩
  | method =>
    exact ⟨rfl,rfl,rfl,⟨FunctionNew.Base.construct_iff.mp rfl,get_iff.mpr rfl,rfl⟩,h.2,h.1⟩
  | getter =>
    exact ⟨rfl,rfl,rfl,⟨FunctionNew.Base.construct_iff.mp rfl,get_iff.mpr rfl⟩,h.2,h.1⟩
  | setter =>
    exact ⟨rfl,rfl,rfl,⟨FunctionNew.Base.construct_iff.mp rfl,set_iff.mpr rfl⟩,h.2,h.1⟩

end Assignment

end JsProof.Test262.ClassInnerName
