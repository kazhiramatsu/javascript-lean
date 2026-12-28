import Test262BoundInvocationSyntax

/-! Shared receiver and argument setup. Object literals get fresh
identities. The only property writes are ordinary writes, with no
user accessors. The argument object and parameter bindings use the
same actual argument vector. None denotes an unsupported evaluation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundInvocation
open Objects
open DescriptorScripts (Store V normalObject root prototypeKey bindName)

def deny : Calls DescriptorScripts.State := fun _ _ _ h => (.typeError,h)

def read (h : Store) (i : ObjectId) (k : Key) : Option V := do
  let (.normal v,_) ← Objects.get deny h i k (.object i) h.nodes.length | none
  return v

def put (h : Store) (i : ObjectId) (k : Key) (v : V) : Option Store := do
  let (.normal true,t) ← Objects.set deny h i k v (.object i) h.nodes.length | none
  return t

def literal (fields : List Field) :=
  fields.foldl (fun (o : Object) f => o.put (.string f.key) (.fresh (bindingValue f.value)))
    normalObject

def setup (p : Program) : Option Store := do
  let h := match p.outer with
    | none => initial
    | some localObj =>
      let (i,t) := initial.allocate (literal localObj.fields)
      bindName t localObj.name (.object i)
  match p.inherited with
  | none => return h
  | some f => put h root (.string f.key) (bindingValue f.value)

def receive (h : Store) : Receiver → Option (V × Store)
  | .absent => some (.undef,h)
  | .literal fields =>
    let (i,t) := h.allocate (literal fields)
    some (.object i,t)
  | .named x => do
    let .object i ← DescriptorScripts.lookup h x | none
    return (.object i,h)

structure Installed where
  heap : Store
  wrapper : ObjectId
  binding : BoundForward.Binding

def bind (p : Program) : Option Installed := do
  let h ← setup p
  let (.normal (.object target),t) := DescriptorScripts.closure h .opaqueFunction | none
  let (receiver,u) ← receive (bindName t p.fn.name (.object target)) p.receiver
  let original ← u.node target
  let (wrapper,v) := u.allocate {prototype := original.prototype}
  return ⟨bindName v p.wrapper (.object wrapper),wrapper,
    ⟨target,receiver,p.bound.map bindingValue⟩⟩

def frame (strict : Bool) (fn : Function) (h : Store) (args : List V) : Option ArgumentScripts.Frame := do
  let (.normal (.object i),t) ← DescriptorScripts.actuals h args | none
  return ArgumentScripts.setup strict ⟨fn.params,[],[]⟩ args t i

theorem binding_order {p : Program} {env : Installed} (hit : bind p = some env) :
    env.binding.args = p.bound.map bindingValue := by
  obtain ⟨h,_,more⟩ := Assign.bind_some_iff.mp hit
  cases yes : DescriptorScripts.closure h .opaqueFunction with
  | mk outcome t =>
    rw [yes] at more
    cases outcome with
    | normal v =>
      cases v with
      | object i =>
        obtain ⟨⟨_,_⟩,_,tail⟩ := Assign.bind_some_iff.mp more
        obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp tail
        cases done
        rfl
      | _ => cases more
    | _ => cases more

theorem parameters_installed {strict : Bool} {fn : Function} {h : Store} {args : List V}
    {m : ArgumentScripts.Frame} (hit : frame strict fn h args = some m) :
    ∃ i t, DescriptorScripts.actuals h args = some (.normal (.object i),t) ∧
      m = ArgumentScripts.setup strict ⟨fn.params,[],[]⟩ args t i ∧
      m.links = (if strict then [] else ArgumentScripts.aliases 0 fn.params args) := by
  obtain ⟨⟨outcome,t⟩,build,rest⟩ := Assign.bind_some_iff.mp hit
  cases outcome with
  | normal v =>
    cases v with
    | object i => cases rest;exact ⟨i,t,build,rfl,rfl⟩
    | _ => cases rest
  | _ => cases rest

end JsProof.Test262.BoundInvocation
