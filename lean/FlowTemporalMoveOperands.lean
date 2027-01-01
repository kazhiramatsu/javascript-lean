import FlowTemporalReadOnly
import Test262TemporalMoveStaged

/-!
Named operands require the correct kind of prior declaration. Inline
property bags first check calendar and policy bindings. A missing year
or unsupported bag never becomes a caught RangeError.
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

abbrev Step := Code TemporalMove.Store

variable {S : Type} {r : Host} {c : TemporalMove.Context} {strict : Bool}
  {sys : Machine TemporalMove.Store} {st mid last : TemporalMove.Store}
  {xs ys : List TemporalMove.Statement} {head : TemporalMove.Statement}
  {x : Start} {amt : Amount} {call : TemporalMove.Call} {out : Answer} {m : Mode}
  {v : DateValue} {src first second : Key} {k : Key} {exp : Expected}

def requireFlag (test : TemporalMove.Store → Bool) (message : String) : Step Unit :=
  TemporalPlans.read (fun st => guard (test st)) message

theorem flag_ok (test : TemporalMove.Store → Bool) (message : String) :
    Observes sys (requireFlag test message) (fun st => guard (test st)) :=
  reading _ _

def makeDate (c : TemporalMove.Context) (x : Start) : Step DateValue :=
  (requireFlag (calendarReady c.p) "missing calendar binding").bind fun _ =>
    (requireFlag (fun st => ready st x.reject) "missing options binding").bind fun _ =>
      TemporalPlans.read (fun _ => fromBag c.p x) "unsupported date input"

theorem make_ok : Observes sys (makeDate c x) (fun st => make c st x) := by
  unfold makeDate make
  exact observe_bind (more := fun _ st => do
    guard (ready st x.reject)
    fromBag c.p x) (flag_ok _ _) (fun _ =>
      observe_bind (more := fun _ _ => fromBag c.p x) (flag_ok _ _) (fun _ => reading _ _))

def dateAt (k : Key) : Step DateValue :=
  TemporalPlans.read (fun st => storedDate st k) "missing date binding"

def durationAt (k : Key) : Step Amount :=
  TemporalPlans.read (fun st => storedDuration st k) "missing duration binding"

theorem dateAt_ok : Observes sys (dateAt k) (fun st => storedDate st k) := reading _ _

theorem durationAt_ok : Observes sys (durationAt k) (fun st => storedDuration st k) := reading _ _

def receiver (c : TemporalMove.Context) : Operand Start → Step DateValue
  | .named k => dateAt k
  | .inlineValue x => makeDate c x

def argument : Operand Amount → Step Amount
  | .named k => durationAt k
  | .inlineValue d =>
    TemporalPlans.read (fun _ => if d.duration.valid then some d else none) "invalid duration"

theorem receiver_ok {source : Operand Start} :
    Observes sys (receiver c source) (fun st => left c st source) := by
  cases source with
  | named => exact dateAt_ok
  | inlineValue => exact make_ok

theorem argument_ok {op : Operand Amount} :
    Observes sys (argument op) (fun st => right st op) := by
  cases op with
  | named => exact durationAt_ok
  | inlineValue => exact reading _ _

end JsProof.Test262.TemporalMoveComposition
