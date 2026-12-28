import Test262ForwardArgumentsFrame

/-! Call the non-strict dynamic function. Only primitive additions
with at least one String are admitted. Parameters use plain function
bindings in a separate local environment. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ForwardArguments
open Objects
open Values (Text)
open DescriptorScripts (Store V)
open ForwardReceiver (global callee)
open Objects.FunctionDispatch

def parametersAt (h : Store) (b : Target) (xs : List V) : Store :=
  ArgumentScripts.parameters { h with extra := { h.extra with locals := [] } } b.params xs

def projected (env : Store) (item : Formal) : Option V := do
  let v ← DescriptorScripts.lookup env item.name
  if !item.length then return v
  let .object i := v | none
  BoundInvocation.read env i Assign.lengthKey

def stringify : V → Option Text
  | .primitive (.text s) => some s
  | .primitive (.number x) => NumberText.render x
  | _ => none

def isString : V → Bool
  | .primitive (.text _) => true
  | _ => false

def append (left right : V) : Option V := do
  guard (isString left || isString right)
  let a ← stringify left
  let b ← stringify right
  guard (decide (a.length + b.length ≤ 9007199254740991))
  return .primitive (.text (a ++ b))

theorem appended {left right v} (ok : append left right = some v) :
    ∃ a b, (isString left || isString right) = true ∧
      stringify left = some a ∧ stringify right = some b ∧
      a.length + b.length ≤ 9007199254740991 ∧ v = .primitive (.text (a ++ b)) := by
  obtain ⟨yes,rest⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨a,first,tail⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,second,last⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨fits,eq⟩ := DescriptorScripts.guard_then.mp last
  cases eq
  exact ⟨a,b,yes,first,second,of_decide_eq_true fits,rfl⟩

def accumulate (env : Store) (left : V) : List Formal → Option V
  | [] => some left
  | part :: rest => do
    let right ← projected env part
    let joined ← append left right
    accumulate env joined rest

def evaluate (env : Store) : List Formal → Option V
  | [] => none
  | first :: rest => do accumulate env (← projected env first) rest

def bodyRun (b : Target) : Invoke DescriptorScripts.State :=
  fun h _ arg actual => do
    let (.object i,s) ← ArrayCallback.bindThis ForwardReceiver.box global false h arg | none
    let value ← evaluate (parametersAt s b actual) b.rhs
    let t ← BoundInvocation.put s i (.string (Assignments.ascii b.property)) value
    return (.normal .undef,t)

def Dispatched (b : Target) (h : Store) (self : V) (args : List V) (t : Store) :=
  ∃ i s value, ArrayCallback.BindsThis ForwardReceiver.box global h false self (.object i) s ∧
    evaluate (parametersAt s b args) b.rhs = some value ∧
    Objects.Set BoundInvocation.deny s i (.string (Assignments.ascii b.property)) value
      (.object i) s.nodes.length (.normal true,t)

theorem dispatched {b h i self args t}
    (ok : bodyRun b h i self args = some (.normal .undef,t)) :
    Dispatched b h self args t := by
  obtain ⟨⟨receiverVal,s⟩,bound,rest⟩ := Assign.bind_some_iff.mp ok
  cases receiverVal with
  | object j =>
    obtain ⟨value,expressed,tail⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨u,updated,eq⟩ := Assign.bind_some_iff.mp tail
    cases eq
    refine ⟨j,s,value,ArrayCallback.bindThis_iff.mp bound,expressed,Objects.set_iff.mpr ?_⟩
    obtain ⟨⟨r,v⟩,written,last⟩ := Assign.bind_some_iff.mp updated
    cases r with
    | normal done => cases done <;> cases last; exact written
    | _ => cases last
  | _ => cases rest

def Transfer (q : Request) (h : Store) (vs : List V) : Prop :=
  match q with
  | .call args => vs = args
  | .apply (.object i) => Arguments.Apply.Listed BoundInvocation.deny h i vs
  | .apply (.primitive .null) | .apply (.primitive .undef) => vs = []
  | _ => False

theorem transferred {h t : Store} {vs : List V} {q : Request}
    (ok : collect (Dense.provide 64) h q = some (.normal vs,t)) :
    t = h ∧ Transfer q h vs := by
  cases q with
  | call => cases ok; exact ⟨rfl,rfl⟩
  | apply v =>
    cases v with
    | object => exact Dense.ordered ok BoundInvocation.deny
    | primitive d => cases d <;> cases ok <;> exact ⟨rfl,rfl⟩
    | symbol => cases ok

def send (b : Target) (h : Store) (self : V) (q : Request) :=
  FunctionDispatch.run (fun _ i => i == callee) (Dense.provide 64) (bodyRun b)
    h self q (.object callee)

theorem sent {b h self q t}
    (ok : send b h self q = some (.normal .undef,t)) :
    ∃ vs, Transfer q h vs ∧ Dispatched b h self vs t := by
  obtain ⟨i,vs,s,_,_,step,called⟩ := normal_iff.mp ok
  obtain ⟨rfl,transfer⟩ := transferred step
  exact ⟨vs,transfer,dispatched called⟩

end JsProof.Test262.ForwardArguments
