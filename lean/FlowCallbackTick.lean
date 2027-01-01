import FlowCallbackOps

/-!
One position of an array callback. Compare property presence, the value
read, the receiver and every argument before comparing the callback's
return and any writes to the result array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Callback
open Observation (Match exit)
open Objects.ArrayCallback (Ops Progress Control Event)

variable {sys : Machine} {s : World} {m : Module} {q : Model} {ops : Ops Slots}

theorem Supports.read (ok : Supports sys s m ops) (h : Heap) (i : Nat) (k : Key) :
    Match sys s h (Callback.read m i k) (Objects.ArraySearch.read ops.base h i k) id :=
  (ok.get h i k).map fun _ => rfl

theorem Supports.probe (ok : Supports sys s m q.ops) (h : Heap) (k : Nat) :
    Match sys s h ((view q).probe m k) (q.probe h k) id := by
  unfold Loop.probe Algorithm.probe Objects.ArrayCallback.Loop.probe Objects.ArraySearch.probe
  have same : (view q).method = q.method := rfl
  rw [same]
  cases q.method.probe with
  | includes => exact ok.read _ _ _
  | indexOf | lastIndexOf =>
    refine (ok.has _ _ _).bind fun hit t => ?_
    cases hit with
    | true => exact ok.read _ _ _
    | false => exact .pure rfl

theorem Supports.store (ok : Supports sys s m q.ops)
    (h : Heap) (k : Nat) (v : Val) (p : Progress) :
    Match sys s h ((view q).store k v p) (q.store h k v p) id := by
  rw [Loop.store,Algorithm.store,Objects.ArrayCallback.Loop.store]
  rw [show (view q).target = q.target from rfl]
  cases q.target with
  | none => intro r t e; cases e
  | some i => exact (ok.create h i k v).map fun _ => rfl

theorem truth_same (x : Val) : Objects.ArrayCallback.truth x = truth x := by cases x <;> rfl

theorem Supports.result (ok : Supports sys s m q.ops)
    (h : Heap) (k : Nat) (p : Progress) (x answer : Val) :
    Match sys s h ((view q).result p k x answer) (q.result h p k x answer) id := by
  rw [Loop.result,Algorithm.result,Objects.ArrayCallback.Loop.result,show (view q).method = q.method from rfl,
    truth_same]
  cases q.method with
  | map => exact ok.store h k answer p
  | filter =>
    cases truth answer with
    | true => exact ok.store _ _ _ _
    | false => exact .pure rfl
  | _ => exact .pure rfl

theorem Supports.present (ok : Supports sys s m q.ops)
    (h : Heap) (p : Progress) (k : Nat) (x : Val) :
    Match sys s h ((view q).present p k x) (q.present h p k x) id := by
  rw [Loop.present,Algorithm.present,Objects.ArrayCallback.Loop.present,
    show (view q).callFor p k x = q.callFor p k x from rfl]
  cases q.callFor p k x with
  | none => exact .pure rfl
  | some f => exact (ok.invoke h f).bind fun answer t => ok.result t k p x answer

def Loop.plan (l : Loop) (p : Progress) (k : Nat) :
    Objects.Completion (Option Val) → Option Objects.ArrayCallback.Invocation
  | .normal (some x) => l.callFor p k x
  | _ => none

def Loop.consume (l : Loop) (p : Progress) (k : Nat) :
    Objects.Completion (Option Val) → Action Control
  | .normal (some x) => l.present p k x
  | .normal none => Act.pure (.more p)
  | .typeError => Act.stop .typeError
  | .throwValue e => Act.stop (.throwValue e)

theorem Supports.consume (ok : Supports sys s m q.ops)
    (h : Heap) (p : Progress) (k : Nat) (obs : Objects.Completion (Option Val)) :
    Match sys s h ((view q).consume p k obs) (q.applySlot p k (obs,h)) id := by
  cases obs with
  | normal val =>
    cases val with
    | none => exact .pure rfl
    | some x => exact ok.present _ _ _ _
  | typeError => exact .typeError
  | throwValue => intro c t got; cases got; exact .done

structure Position (sys : Machine) (m : Module) (l : Loop) (p : Progress) (pos : Nat)
    (start : World) (ev : Event) (out : Exit Control) (after : World) : Prop where
  index : ev.index = l.index pos
  plan : ev.call = l.plan p ev.index ev.slot
  steps : ∃ u, Runs sys (l.probe m ev.index) start (exit id ev.slot) u ∧
    Runs sys (l.consume p ev.index ev.slot) u out after

theorem Position.runs {l : Loop} {p : Progress} {pos : Nat} {ev : Event}
    {out : Exit Control} {t : World} (step : Position sys m l p pos s ev out t) :
    Runs sys (l.tick m p (l.index pos)) s out t := by
  rw [← step.index,Loop.tick,Algorithm.tick,Algorithm.bind]
  obtain ⟨u,read,res⟩ := step.steps
  apply read.bind
  cases h : ev.slot with
  | normal val => rw [h] at res; cases val <;> exact res
  | _ => rw [h] at res; exact res

theorem Supports.position (ok : Supports sys s m q.ops)
    {h : Heap} {p : Progress} {pos : Nat} {step : Objects.ArrayCallback.Tick Slots}
    (tick : q.tick h p pos = some step) :
    Position sys m (view q) p pos {s with heap := h} step.event
      (exit id step.result) {s with heap := step.heap} := by
  obtain ⟨⟨obs,u⟩,read,applySlot,ev⟩ := Objects.ArrayCallback.tick_iff.mp tick
  rw [ev]
  refine ⟨rfl,?_,{s with heap := u},ok.probe _ _ _ _ read,
    ok.consume _ _ _ _ _ _ applySlot⟩
  cases obs with
  | normal val => cases val <;> rfl
  | _ => rfl

end JsProof.Flow.Callback
