import Test262BoundInvocationBody

/-! The bound exotic methods dispatch to one ordinary target. The
constructor first obtains its effective newTarget's prototype, then
allocates a new receiver before running the target. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation
open Objects
open DescriptorScripts (Store V prototypeKey)
open BoundForward (baseResult)

def named (fn : Function) (h : Store) (id : ObjectId) :=
  decide (DescriptorScripts.lookup h fn.name = some (.object id))

def call (strict : Bool) (fn : Function) : BoundForward.Call DescriptorScripts.State :=
  fun h id self args => do
    guard (named fn h id)
    let (v,t) ← body fn strict h (scriptThis strict self) args
    return (.normal v,t)

def instantiate (proto : ObjectId) : Object := {prototype := some proto}

def build (strict : Bool) (fn : Function) : BoundForward.Build DescriptorScripts.State :=
  fun h id args newTarget => do
    guard (named fn h id)
    let .object proto ← read h newTarget prototypeKey | none
    let (i,u) := h.allocate (instantiate proto)
    let (v,t) ← body fn strict u (.object i) args
    return (.normal (baseResult i v),t)

def constructed (strict : Bool) (p : Program) (s : Installed) : Option (V × Store) := do
  let (.normal i,t) ← s.binding.construct s.wrapper .ordinary (build strict p.fn) s.heap
    (p.actual.map bindingValue) s.wrapper | none
  return (.object i,t)

def dispatched (strict : Bool) (p : Program) (s : Installed) : Option (V × Store) := do
  let (.normal v,t) ← s.binding.invoke (call strict p.fn) s.heap .undef (p.actual.map bindingValue)
    | none
  return (v,t)

def run (strict : Bool) (p : Program) (s : Installed) :=
  if p.instanceName.isSome then constructed strict p s else dispatched strict p s

def Called (strict : Bool) (p : Program) (s : Installed) (v : V) (t : Store) :=
  DescriptorScripts.lookup s.heap p.fn.name = some (.object s.binding.target) ∧
  Returned p.fn strict s.heap (scriptThis strict s.binding.receiver)
    (s.binding.args ++ p.actual.map bindingValue) v t

def Constructed (strict : Bool) (p : Program) (s : Installed) (v : V) (t : Store) :=
  DescriptorScripts.lookup s.heap p.fn.name = some (.object s.binding.target) ∧
  ∃ proto i u result, read s.heap s.binding.target prototypeKey = some (.object proto) ∧
    s.heap.allocate (instantiate proto) = (i,u) ∧ s.heap.node i = none ∧
    Returned p.fn strict u (.object i) (s.binding.args ++ p.actual.map bindingValue) result t ∧
    v = .object (baseResult i result)

variable {strict : Bool} {p : Program} {s : Installed} {v : V} {t : Store}

theorem dispatched_iff : dispatched strict p s = some (v,t) ↔ Called strict p s v t := by
  unfold dispatched BoundForward.Binding.invoke call Called
  constructor
  · intro ok
    obtain ⟨_,invoked,last⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨same,more⟩ := DescriptorScripts.guard_then.mp invoked
    obtain ⟨⟨_,_⟩,exec,eq⟩ := Assign.bind_some_iff.mp more
    cases eq;cases last
    exact ⟨of_decide_eq_true same,body_iff.mp exec⟩
  · rintro ⟨target,exec⟩
    refine Assign.bind_some_iff.mpr ⟨(.normal v,t),?_,rfl⟩
    exact DescriptorScripts.guard_then.mpr ⟨decide_eq_true target,
      Assign.bind_some_iff.mpr ⟨_,body_iff.mpr exec,rfl⟩⟩

theorem constructed_iff : constructed strict p s = some (v,t) ↔ Constructed strict p s v t := by
  unfold constructed Constructed
  rw [BoundForward.self _ _ _ .ordinary]
  unfold build
  constructor
  · intro ok
    obtain ⟨_,invoked,last⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨same,more⟩ := DescriptorScripts.guard_then.mp invoked
    obtain ⟨base,readProto,allocation⟩ := Assign.bind_some_iff.mp more
    cases base with
    | object proto =>
      obtain ⟨⟨returned,_⟩,exec,eq⟩ := Assign.bind_some_iff.mp allocation
      cases eq;cases last
      exact ⟨of_decide_eq_true same,proto,_,_,returned,readProto,rfl,
        s.heap.allocate_fresh (instantiate proto),body_iff.mp exec,rfl⟩
    | _ => cases allocation
  · rintro ⟨target,proto,i,u,out,found,allocation,_,exec,rfl⟩
    cases allocation
    refine Assign.bind_some_iff.mpr ⟨(.normal (baseResult _ out),t),?_,rfl⟩
    exact DescriptorScripts.guard_then.mpr ⟨decide_eq_true target,
      Assign.bind_some_iff.mpr ⟨_,found,Assign.bind_some_iff.mpr ⟨_,body_iff.mpr exec,rfl⟩⟩⟩

def Ran (strict : Bool) (p : Program) (s : Installed) (v : V) (t : Store) : Prop :=
  if p.instanceName.isSome then Constructed strict p s v t else Called strict p s v t

theorem run_iff : run strict p s = some (v,t) ↔ Ran strict p s v t := by
  unfold run Ran
  cases p.instanceName.isSome with
  | true => exact constructed_iff
  | false => exact dispatched_iff

end JsProof.Test262.BoundInvocation
