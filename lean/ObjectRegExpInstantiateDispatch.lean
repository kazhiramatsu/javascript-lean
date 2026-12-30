import ObjectRegExpInstantiate

/-! Dispatch can return a branded argument before looking up any
prototype or converting either argument. Only the other branch
allocates. The surrounding caller supplies a stable slot table for
the duration of dispatch and conversion. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpInstantiate
open Values (Text)
open RegExpConstructor (Ops protoKey convert Converted convert_iff raw)
open RegExpDispatch (Choice Mode)
open RegExpRecompile (Memory Runtime Reply finish Finished finished_iff Exit)
variable {α S : Type}

def flags (m : Memory α S) (i : ObjectId) := (m.slots i).map (·.flags)

def dispatch (ops : Ops S) (rt : Runtime α S) (mode : Mode) (m : Memory α S)
    (i : ObjectId) (f : Value) : Option (Reply α S) := do
  let (.normal choice,h) ← RegExpDispatch.run ops (flags m) mode m.heap i f | none
  match choice with
  | .reuse j => some (.returned j,{m with heap := h})
  | .prepare p g => instantiate ops rt {m with heap := h} p g

inductive Dispatched (ops : Ops S) (rt : Runtime α S) (mode : Mode) (m : Memory α S)
    (i : ObjectId) (f : Value) : Reply α S → Prop
  | reuse : RegExpDispatch.Ran ops (flags m) mode m.heap i f (.normal (.reuse j),h) →
      mode = .call → f = .undef → i = j →
      Dispatched ops rt mode m i f (.returned j,{m with heap := h})
  | fresh : RegExpDispatch.Ran ops (flags m) mode m.heap i f (.normal (.prepare p g),h) →
      Instantiated ops rt {m with heap := h} p g out → Dispatched ops rt mode m i f out

theorem dispatched (ok : dispatch ops rt mode m i f = some out) :
    Dispatched ops rt mode m i f out := by
  unfold dispatch at ok
  obtain ⟨_,run,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next choice h =>
    have actual := RegExpDispatch.run_iff.mp run
    cases choice with
    | reuse j =>
      obtain ⟨a,b,c,_⟩ := RegExpDispatch.reuse_iff.mp actual
      cases ok
      exact .reuse actual a b c
    | prepare p g => exact .fresh actual (instantiated ok)
  next => cases ok

theorem reused {ops : Ops S} {m : Memory α S}
    (matchValue : ops.strings.isRegExp m.heap (.object i) = some (.normal true,t))
    (same : Get ops.getter t i SpeciesConstructor.ctorKey (.object i) ops.fuel
      (.normal (.object ops.ctor),h)) (rt : Runtime α S) :
    dispatch ops rt .call m i .undef = some (.returned i,{m with heap := h}) := by
  have ran : RegExpDispatch.Ran ops (flags m) .call m.heap i .undef (.normal (.reuse i),h) :=
    RegExpDispatch.reuse_iff.mpr ⟨rfl,rfl,rfl,t,matchValue,same⟩
  rw [dispatch,RegExpDispatch.run_iff.mpr ran]
  rfl

end JsProof.Objects.RegExpInstantiate
