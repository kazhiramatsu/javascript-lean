import FlowClassYieldSpreadArray
import FlowClassYieldSpreadCopy
import Test262YieldSpreadMachine

/-! The identity allocated before suspension remains the target on
    resumption. The first next argument is ignored, relays yield the
    sent value, and exhaustion never executes the literal again. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)

def suspend (n : Nat) (task : Task) (v : V := .undef) : Code Data Segment :=
  .read fun d => .done (waiting d n task v)

def complete (i : ObjectId) : Code Data Segment :=
  .read fun d => .done (sent d i)

def advance (i : ObjectId) : List Piece → Code Data Segment
  | [] => complete i
  | .spread n :: tail => suspend n (.object i tail)
  | .field k v :: tail => (field i k v).bind fun _ => advance i tail

theorem advance_effect (i ps d) :
    effect (advance i ps) d = (advanceObject i d ps).map (fun r => (r,r.data)) := by
  induction ps generalizing d with
  | nil => rfl
  | cons piece tail ih =>
    cases piece with
    | spread _ => rfl
    | field k v =>
      rw [advance,sequence,field_effect,advanceObject]
      cases d.field i k v with
      | none => rfl
      | some t => exact ih t

def begin : Literal → Code Data Segment
  | .array n => (emit Data.reserveArray).bind fun i => suspend n (.array i)
  | .object ps => (emit Data.reserveObject).bind fun i => advance i ps

theorem begin_effect (lit d) :
    effect (begin lit) d = (beginLiteral d lit).map (fun r => (r,r.data)) := by
  cases lit with
  | array _ => rfl
  | object ps =>
    rw [begin,sequence,Flow.Linear.emit_effect]
    exact advance_effect d.reserveObject.1 ps d.reserveObject.2

def segment (lit : Literal) (v : V) : Status → Code Data Segment
  | .start => begin lit
  | .waiting (n+1) task => suspend n task v
  | .waiting 0 (.array i) => (spreadArray i v).bind fun _ => complete i
  | .waiting 0 (.object i ps) => (spreadObject i v).bind fun _ => advance i ps
  | .sent | .done => .read fun d => .done (exhausted d)

theorem segment_effect (lit v status d) :
    effect (segment lit v status) d = (resume lit d v status).map (fun r => (r,r.data)) := by
  cases status with
  | start => exact begin_effect lit d
  | sent | done => rfl
  | waiting n task =>
    cases n with
    | succ _ => rfl
    | zero =>
      cases task with
      | array i =>
        rw [segment,sequence,spread_array,resume]
        cases d.spreadArray i v <;> rfl
      | object i ps =>
        rw [segment,sequence,spread_object,resume]
        cases d.spreadObject i v with
        | none => rfl
        | some t => exact advance_effect i ps t

def tick (body : Body) (count : Nat) (status : Status) (v : V) : Code Data StepResult :=
  let n := status.update count body.amount
  insist (decide (n ≤ 9007199254740991)) <|
    (segment body.literal v status).bind fun part => .done ⟨n,part⟩

theorem tick_effect (body count status v d) :
    effect (tick body count status v) d =
      (next body d count status v).map (fun result => (result,result.segment.data)) := by
  unfold tick next
  dsimp only
  cases decide (status.update count body.amount ≤ 9007199254740991)
  · rfl
  change effect (Flow.Plan.bind _ _) d = _
  rw [sequence,segment_effect]
  cases resume body.literal d v status <;> rfl

theorem tick_trace {body count status v d r} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (tick body count status v) d)
      (Flow.VM.start (.done r) r.segment.data) ↔ Tick body d count status v r := by
  rw [Flow.Linear.trace_iff,tick_effect,← tick_iff]
  cases next body d count status v with
  | none => constructor <;> intro no <;> cases no
  | some x => constructor <;> intro ok <;> cases ok <;> rfl

end JsProof.Test262.YieldSpread.YieldFlow
