import FlowTemporalMoveOperands

/-!
A calendar operation can return a normal date, raise RangeError, or
be outside the supported calendar. The first result of a round trip
feeds the second operation. Its RangeError stops the chain immediately.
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

def shift (c : TemporalMove.Context) (v : DateValue) (d : Amount) (reject : Bool) : Step Answer :=
  TemporalPlans.read (fun _ => Shift.perform c.p.system c.p.kind v d c.sub reject)
    "calendar shift outside the supported range"

theorem shift_ok {reject : Bool} :
    Observes sys (shift c v amt reject)
      (fun _ => Shift.perform c.p.system c.p.kind v amt c.sub reject) := reading _ _

def calculate (c : TemporalMove.Context) (call : TemporalMove.Call) : Step Answer :=
  (receiver c call.source).bind fun base =>
    (argument call.byAmount).bind fun duration =>
      (requireFlag (fun st => ready st call.reject) "missing overflow option").bind fun _ =>
        shift c base duration call.reject

theorem calculate_ok : Observes sys (calculate c call) (fun st => compute c st call) := by
  unfold calculate compute
  exact observe_bind (more := fun base st => do
    let d ← right st call.byAmount
    guard (ready st call.reject)
    Shift.perform c.p.system c.p.kind base d c.sub call.reject) receiver_ok fun base =>
      observe_bind (more := fun d st => do
        guard (ready st call.reject)
        Shift.perform c.p.system c.p.kind base d c.sub call.reject) argument_ok fun d =>
          observe_bind (more := fun _ _ =>
            Shift.perform c.p.system c.p.kind base d c.sub call.reject)
            (flag_ok _ _) (fun _ => shift_ok)

theorem calculate_trace : Trace (calculate c call) st out last ↔
    compute c st call = some out ∧ st = last :=
  trace_iff.trans calculate_ok

theorem unknown (missing : compute c st call = none) :
    ¬ Trace (calculate c call) st out last := by
  intro run
  have some := (calculate_trace.mp run).1
  rw [missing] at some
  cases some

def back (c : TemporalMove.Context) (base : DateValue) (k : Key) : Step DateValue :=
  (durationAt k).bind fun d =>
    (shift c base d false).bind fun
    | .normal result => .done result
    | .rangeError => .blocked "second shift raised RangeError"

def backValue (c : TemporalMove.Context) (base : DateValue) (k : Key)
    (st : TemporalMove.Store) : Option DateValue := do
  let d ← storedDuration st k
  let .normal z ← Shift.perform c.p.system c.p.kind base d c.sub false | none
  return z

theorem back_ok : Observes sys (back c v k) (backValue c v k) := by
  unfold back backValue
  exact observe_bind (more := fun d _ => do
    let .normal z ← Shift.perform c.p.system c.p.kind v d c.sub false | none
    return z) durationAt_ok fun _ =>
      observe_bind (more := fun out _ => match out with
        | .normal z => some z
        | _ => none) shift_ok fun out => by
          cases out with
          | normal => exact unchanged _
          | rangeError => exact unavailable _

def around (c : TemporalMove.Context) (src first second : Key) : Step DateValue :=
  (dateAt src).bind fun base =>
    (durationAt first).bind fun d =>
      (shift c base d false).bind fun
      | .normal middle => back c middle second
      | .rangeError => .blocked "first shift raised RangeError"

theorem around_ok :
    Observes sys (around c src first second) (fun st => twice c st src first second) := by
  unfold around twice
  exact observe_bind (more := fun base st => do
    let d ← storedDuration st first
    let .normal t ← Shift.perform c.p.system c.p.kind base d c.sub false | none
    backValue c t second st) dateAt_ok fun base =>
      observe_bind (more := fun d st => do
        let .normal t ← Shift.perform c.p.system c.p.kind base d c.sub false | none
        backValue c t second st) durationAt_ok fun _ =>
          observe_bind (more := fun out st => match out with
            | .normal t => backValue c t second st
            | _ => none) shift_ok fun out => by
              cases out with
              | normal => exact back_ok
              | rangeError => exact unavailable _

theorem around_trace :
    Trace (around c src first second) st v last ↔
      twice c st src first second = some v ∧ st = last :=
  trace_iff.trans around_ok

end JsProof.Test262.TemporalMoveComposition
