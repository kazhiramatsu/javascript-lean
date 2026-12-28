import Test262RegExpDetachedRealm

/-! The callback uses the global object supplied as thisArg.
Object.defineProperty reads a fresh descriptor with a callable get
field. The installed own accessor has no setter and defaults to
non-enumerable and non-configurable. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpDetached
open Objects
open Values (Text)
open StringScripts (World State getter)
open RegExpIterator (globalId)
open RegExpFlagError (getterField fn)
open RegExpAccessor (Allocated allocated)
open RegExpMatch (resolve Resolved resolved)
open ArrayCallback (Invocation)

def hooks (id : ObjectId) : Properties.Hooks State :=
  ⟨getter,fun _ i => decide (i = id)⟩

def accessor (id : ObjectId) := Descriptor.accessor (some id) none false false

def present (h : World) (s : Text) (id : ObjectId) :=
  (h.node globalId).bind (·.own (.string s)) = some (accessor id)

def define (h : World) (s : Text) : Option World := do
  if resolve h RegExpAttributes.method then
    let (attr,id,t) := getterField h
    let (.normal (.object target),u) ← Properties.defineProperty .object (hooks id)
      t 3 global (.string s) (.object attr) | none
    if target = globalId ∧ (u.node globalId).bind (·.own (.string s)) = some (accessor id) then
      return u
    else none
  else none

structure Defined (h : World) (s : Text) (u : World) : Prop where
  methodRead : Resolved h RegExpAttributes.method
  install : ∃ attr id t, Allocated h attr id t ∧
    Properties.defineProperty .object (hooks id) t 3 global (.string s) (.object attr) =
      some (.normal global,u) ∧
    (∃ d z before after, Properties.toDescriptor (hooks id) t 3 (.object attr) =
        some (.normal d,z) ∧ d.valid = true ∧ z.node globalId = some before ∧
      Properties.Applied before (.string s) d after ∧ u.node globalId = some after ∧
      u = z.setNode globalId after) ∧ present u s id

theorem defined (ok : define h s = some u) : Defined h s u := by
  unfold define at ok
  dsimp only at ok
  split at ok
  next path =>
    obtain ⟨⟨result,t⟩,sent,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next i _ eq =>
      cases eq
      split at done
      next valid =>
        obtain ⟨same,seen⟩ := valid
        subst i
        cases done
        exact ⟨resolved path,_,_,_,allocated h,sent,Properties.successful_definition sent,seen⟩
      next => cases done
    next => cases done
  next => cases ok

def invoke (cb : ObjectId) (h : World) (req : Invocation) : Option (Outcome State Objects.Value) := do
  let .primitive (.text s) :: _ := req.args | none
  if req.callback = .object cb ∧ req.thisArg = global then
    let t ← define h s
    return (.normal .undef,t)
  else none

def ops (cb : ObjectId) : ArrayCallback.Ops State where
  base := ArrayCallback.Dense.base getter
  callable _ v := decide (v = .object cb)
  invoke := invoke cb
  allocate := fun _ _ _ => none
  create := fun _ _ _ _ => none

theorem invoked (ok : invoke cb h req = some out) :
    ∃ s xs t, req.args = Objects.Value.primitive (.text s)::xs ∧
      req.callback = .object cb ∧ req.thisArg = global ∧
      Defined h s t ∧ out = (Objects.Completion.normal .undef,t) := by
  unfold invoke at ok
  split at ok
  next s xs shape =>
    split at ok
    next valid =>
      obtain ⟨t,sent,done⟩ := Assign.bind_some_iff.mp ok
      exact ⟨s,xs,t,shape,valid.1,valid.2,defined sent,(Option.some.inj done).symm⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpDetached
