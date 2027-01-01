import FlowTemporalDistanceCall

/-!
The compact store is replayed independently. Each distance check
reads the two dates in order, resolves its largestUnit option, computes
the difference and checks the duration fields before marking the store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistanceComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open GeneratorMeta (V key ascii)
open TemporalMerge (Params Calendars At)
open TemporalMove (Context Store)
open TemporalDistance (Host Call)
open TopLevel (Env)
open TemporalDense
open Values (Text)
variable {S : Type} {w t u m : World S} {a b l : Calendars}
  {i j : ObjectId} {v z : DateValue} {d : Shift.Amount} {r : Host} {strict opt : Bool} {c : Context}
  {e f g : Env} {msg : Text} {target : Object}
open TemporalDistance (Action)
variable {xs ys : List Action} {x : Call}

open TemporalPlans (Observes Updates observe_bind update_bind reading writing unchanged Machine)
open TemporalMoveComposition (Step requireFlag receiver_ok flag_ok)
open TemporalDistance (settings)
variable {sys : Machine Store} {y : Action} {mid start stop : Store}

def evaluate (c : Context) (v z : DateValue) (x : Call) : Step Shift.Amount :=
  (TemporalPlans.read (fun _ => settings c.p.kind.family x.largest) "unsupported largestUnit").bind
    fun unit => (TemporalPlans.read
      (fun _ => Difference.compute c.p.system c.p.kind c.sub v z unit) "invalid difference").bind
      fun delta => (requireFlag
        (fun _ => TemporalHelpers.check (.duration delta.duration) .duration x.args)
        "duration mismatch").bind fun _ => .done delta

theorem evaluate_ok :
    Observes sys (evaluate c v z x) (fun _ => TemporalDistance.evaluate c v z x) := by
  unfold evaluate TemporalDistance.evaluate
  exact observe_bind (more := fun unit _ => do
    let delta ← Difference.compute c.p.system c.p.kind c.sub v z unit
    guard (TemporalHelpers.check (.duration delta.duration) .duration x.args)
    return delta) (reading _ _) fun _ =>
      observe_bind (more := fun (delta : Shift.Amount) _ => do
        guard (TemporalHelpers.check (.duration delta.duration) .duration x.args)
        return delta) (reading _ _) fun delta =>
          observe_bind (more := fun _ _ => some delta) (flag_ok _ _) fun _ => unchanged delta

def compute (c : Context) (x : Call) : Step Shift.Amount :=
  (TemporalMoveComposition.receiver c x.first).bind fun one =>
    (TemporalMoveComposition.receiver c x.second).bind fun two => evaluate c one two x

theorem compute_ok : Observes sys (compute c x) (fun s => TemporalDistance.compute c s x) :=
  observe_bind (more := fun one s => do
    TemporalDistance.evaluate c one (← TemporalMove.left c s x.second) x) receiver_ok
      fun one => observe_bind (more := fun two _ => TemporalDistance.evaluate c one two x)
        receiver_ok fun _ => evaluate_ok

def symbolic (c : Context) : Action → Step Unit
  | .plain item => TemporalMoveComposition.step c item
  | .assertion call => (compute c call).bind fun _ =>
      TemporalPlans.write fun s => {s with tested := true}

theorem symbolic_ok : Updates sys (symbolic c y) (fun s => TemporalDistance.update c s y) := by
  cases y with
  | plain s => exact TemporalMoveComposition.step_ok
  | assertion x =>
    exact update_bind (more := fun _ s => some {s with tested := true}) compute_ok
      fun _ => writing (W:=Store) (fun s => {s with tested := true})

def Segment (c : Context) (start : Store) (xs : List Action) (stop : Store) :=
  TemporalPlans.Trace (Flow.Series.compile (symbolic c) xs) start () stop

theorem segment_iff : Segment c start xs stop ↔ TemporalDistance.run c start xs = some stop := by
  unfold Segment
  rw [TemporalPlans.trace_iff]
  induction xs generalizing start with
  | nil => rw [Flow.Series.empty,TemporalDistance.run,Option.some.injEq]
  | cons y ys ih =>
    rw [Flow.Series.cons,TemporalDistance.run]
    constructor
    · rintro ⟨m,one,rest⟩
      have stepped : TemporalDistance.update c start y = some m := symbolic_ok.mp one
      rw [stepped]
      exact ih.mp rest
    · intro h
      obtain ⟨m,one,rest⟩ := Shift.unpack h
      exact ⟨m,symbolic_ok.mpr one,ih.mpr rest⟩

theorem segment_append :
    Segment c start (xs ++ ys) stop ↔ ∃ mid, Segment c start xs mid ∧ Segment c mid ys stop :=
  Flow.Series.trace_append

theorem segment_unique (a : Segment c start xs mid) (b : Segment c start xs stop) : mid = stop :=
  Option.some.inj ((segment_iff.mp a).symm.trans (segment_iff.mp b))

end JsProof.Test262.TemporalDistanceComposition
