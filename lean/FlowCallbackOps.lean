import FlowObserve

/-!
Supply the shared Test262 callback model with the same primitive actions
as Flow. A correspondence proof can use another implementation of those
actions as well, provided each completed primitive has a derivation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Observation (Match observe observe_sound)
open Objects.ArrayCallback (Ops Method Progress Control)

abbrev Model := Objects.ArrayCallback.Loop Slots
abbrev Input := Objects.ArrayCallback.Request

def view (q : Model) : Loop := ⟨q.request,q.receiver,q.length,q.target⟩

def invoke (call : Objects.ArrayCallback.Invocation) :=
  Act.invoke call.callback call.thisArg call.args

structure Supports (sys : Machine) (s : World) (m : Module) (ops : Ops Slots) : Prop where
  box : ∀ h x, Match sys s h (Callback.box x) (ops.base.box h x) id
  get : ∀ h i k, Match sys s h (Act.readAt m i k) (ops.base.get h i k) id
  has : ∀ h i k, Match sys s h (Callback.has i k) (ops.base.has h i k) id
  convert : ∀ h x, Match sys s h (Callback.convert x) (ops.base.convert h x) id
  callable : ∀ h x, ops.callable h x = Callback.callable m x
  invoke : ∀ h f, Match sys s h (Callback.invoke f) (ops.invoke h f) id
  allocate : ∀ h i n, Match sys s h (Callback.allocate m i n) (ops.allocate h i n) id
  create : ∀ h i k x, Match sys s h (ArrayStore.create i k x) (ops.create h i k x) id

def opsFor (m : Module) (s : World) (fuel : Nat) : Ops Slots where
  base := {
    box := fun h x => observe m s fuel h (box x)
    get := fun h i k => observe m s fuel h (Act.readAt m i k)
    has := fun h i k => observe m s fuel h (has i k)
    convert := fun h x => observe m s fuel h (convert x) }
  callable := fun _ x => callable m x
  invoke := fun h f => observe m s fuel h (invoke f)
  allocate := fun h i n => observe m s fuel h (allocate m i n)
  create := fun h i k x => observe m s fuel h (ArrayStore.create i k x)

theorem implements (m : Module) (s : World) (fuel : Nat) :
    Supports (system m) s m (opsFor m s fuel) where
  box h _ := observe_sound m s fuel h _
  get h _ _ := observe_sound m s fuel h _
  has h _ _ := observe_sound m s fuel h _
  convert h _ := observe_sound m s fuel h _
  callable _ _ := rfl
  invoke h _ := observe_sound m s fuel h _
  allocate h _ _ := observe_sound m s fuel h _
  create h _ _ _ := observe_sound m s fuel h _

variable {sys : Machine} {s : World} {m : Module} {ops : Ops Slots}

theorem Supports.toObject (ok : Supports sys s m ops) (h : Heap) (v : Val) :
    Match sys s h (Callback.box v) (Objects.ArraySearch.toObject ops.base h v) id := by
  cases v with
  | object i => exact .pure rfl
  | symbol _ => exact ok.box _ _
  | primitive d =>
    cases d with
    | null | undef => exact .typeError
    | _ => exact ok.box _ _

theorem Supports.ready (ok : Supports sys s m ops)
    (h : Heap) (r : Input) (i n : Nat) :
    Match sys s h (Callback.ready m r i n) (Objects.ArrayCallback.ready ops r i n h) view := by
  rw [Callback.ready,Algorithm.select,Objects.ArrayCallback.ready,ok.callable]
  split
  · cases r.method.allocation n with
    | none => exact .pure rfl
    | some a => exact (ok.allocate h i a).map fun _ => rfl
  · exact .typeError

theorem Supports.prepare (ok : Supports sys s m ops) (h : Heap) (r : Input) :
    Match sys s h (Callback.prepare m r) (Objects.ArrayCallback.prepare ops h r) view := by
  rw [Callback.prepare_eq,Objects.ArrayCallback.prepare]
  refine (ok.toObject _ _).bind fun i t => ?_
  refine (ok.get _ _ _).bind fun size u => ?_
  refine (ok.convert _ _).bind fun measured v => ?_
  exact ok.ready v r i (Objects.ArraySearch.toLength measured)

theorem prepared_ops {q : Model} {h t : Heap} {r : Input}
    (seen : Objects.ArrayCallback.prepare ops h r = some (.normal q,t)) : q.ops = ops := by
  obtain ⟨⟨boxed,_⟩,_,length⟩ := Objects.Assign.bind_some_iff.mp seen
  cases boxed with
  | normal i =>
    obtain ⟨⟨size,_⟩,_,measure⟩ := Objects.Assign.bind_some_iff.mp length
    cases size with
    | normal v =>
      obtain ⟨⟨measured,_⟩,_,ready⟩ := Objects.Assign.bind_some_iff.mp measure
      cases measured with
      | normal n =>
        unfold Objects.Outcome.bind at ready
        dsimp only at ready
        rw [Objects.ArrayCallback.ready] at ready
        split at ready
        · split at ready
          · cases ready; rfl
          · obtain ⟨⟨target,_⟩,_,eq⟩ := Objects.Assign.map_some ready
            cases target <;> cases eq
            rfl
        · cases ready
      | _ => cases ready
    | _ => cases measure
  | _ => cases length

end JsProof.Flow.Callback
