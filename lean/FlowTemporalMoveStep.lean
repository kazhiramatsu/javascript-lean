import FlowTemporalMoveCheck

/-!
Every source statement compiles to its operand plans, checks and
a final store operation. Only a genuine raised answer may satisfy a
rejection test. An unsuccessful operation has no successful VM run.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMoveComposition
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Expected Calendars)
open TemporalBoundary (Host Live Start)
open TemporalDay (Extension)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove TemporalPlans
open Flow (Runs)


variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}

def insert (k : Key) (item : Item) : Step Unit := write fun st => st.insert k item

theorem insert_ok {item : Item} :
    Updates sys (insert k item) (fun st => some (st.insert k item)) :=
  writing (W := TemporalMove.Store) (fun st => st.insert k item)

def step (c : TemporalMove.Context) : TemporalMove.Statement → Step Unit
  | .calendar => insert cal .calendar
  | .options => insert policy .options
  | .duration k amount =>
    (requireFlag (fun _ => amount.duration.valid) "invalid duration").bind fun _ =>
      insert k (.duration amount)
  | .date k x => (makeDate c x).bind fun v => insert k (.date v)
  | .inspect src expected => (receiver c src).bind (inspect c expected)
  | .normal call expected => (calculate c call).bind (normal c expected)
  | .rejected call => (calculate c call).bind rejected
  | .roundTrip kind src a b expected => roundTrip c kind src a b expected

theorem step_ok : Updates sys (step c head) (fun st => update c st head) := by
  cases head with
  | calendar | options => exact insert_ok
  | duration k amount =>
    exact update_bind (more := fun _ st => some (st.insert k (.duration amount)))
      (flag_ok _ _) (fun _ => insert_ok)
  | date k x =>
    exact update_bind (more := fun v st => some (st.insert k (.date v))) make_ok
      (fun _ => insert_ok)
  | inspect src expected =>
    exact update_bind (more := fun v st => do
      guard (expected.ok c.p v)
      return {st with tested := true}) receiver_ok fun _ => inspect_ok
  | normal call expected =>
    exact update_bind (more := fun out st => do
      let .normal v := out | none
      guard (expected.ok c.p v)
      return {st with tested := true}) calculate_ok fun _ => normal_ok
  | rejected call =>
    exact update_bind (more := fun out st => do
      let .rangeError := out | none
      return {st with tested := true}) calculate_ok fun _ => rejected_ok
  | roundTrip => exact roundTrip_ok

theorem step_iff :
    Runs sys (step c head) st () last ↔ update c st head = some last := step_ok

theorem step_trace :
    Trace (step c head) st () last ↔ update c st head = some last :=
  trace_iff.trans step_iff

theorem rejection_iff : Trace (step c (.rejected call)) st () last ↔
    Trace (calculate c call) st .rangeError st ∧ {st with tested := true} = last := by
  rw [step_trace,calculate_trace,update]
  cases result : compute c st call with
  | none => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1.1⟩
  | some value =>
    cases value with
    | rangeError =>
      constructor
      · intro ok; cases ok; exact ⟨⟨rfl,rfl⟩,rfl⟩
      · rintro ⟨_,rfl⟩; rfl
    | normal => exact ⟨(fun bad => by cases bad),fun bad => by cases bad.1.1⟩

theorem no_false_positive (missing : compute c st call = none) :
    ¬ Trace (step c (.rejected call)) st () last :=
  fun run => unknown missing (rejection_iff.mp run).1

end JsProof.Test262.TemporalMoveComposition
