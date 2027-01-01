import FlowTemporalMoveCalculate

/-!
A helper comparison writes the tested bit only after the expected
fields agree. The scratch cell is checked before a round trip and
committed only after its result is available.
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

def compare (c : TemporalMove.Context) (exp : Expected) (v : DateValue) : Step Unit :=
  requireFlag (fun _ => exp.ok c.p v) "Temporal helper field mismatch"

def mark : Step Unit := write fun st => {st with tested := true}

def inspect (c : TemporalMove.Context) (exp : Expected) (v : DateValue) : Step Unit :=
  (compare c exp v).bind fun _ => mark

theorem inspect_ok : Updates sys (inspect c exp v) (fun st => do
    guard (exp.ok c.p v)
    return {st with tested := true}) :=
  update_bind (more := fun _ st => some {st with tested := true}) (flag_ok _ _)
    fun _ => writing (W := TemporalMove.Store) (fun st => {st with tested := true})

def normal (c : TemporalMove.Context) (exp : Expected) : Answer → Step Unit
  | .normal value => inspect c exp value
  | .rangeError => .blocked "expected a normal calendar shift"

def rejected : Answer → Step Unit
  | .normal _ => .blocked "expected RangeError"
  | .rangeError => mark

theorem normal_ok : Updates sys (normal c exp out) (fun st => do
    let .normal v := out | none
    guard (exp.ok c.p v)
    return {st with tested := true}) := by
  cases out with
  | normal => exact inspect_ok
  | rangeError => exact stopped _

theorem rejected_ok : Updates sys (rejected out) (fun st => do
    let .rangeError := out | none
    return {st with tested := true}) := by
  cases out with
  | normal => exact stopped _
  | rangeError => exact writing _

def mode (m : Mode) : Step Scratch :=
  TemporalPlans.read (fun st => change st.slot m) "invalid calculatedStart binding mode"

def commit (c : TemporalMove.Context) (exp : Expected) (slot : Scratch)
    (v : DateValue) : Step Unit :=
  (compare c exp v).bind fun _ => write fun st => {st with slot, tested := true}

theorem commit_ok {slot : Scratch} : Updates sys (commit c exp slot v) (fun st => do
    guard (exp.ok c.p v)
    return {st with slot, tested := true}) :=
  update_bind (more := fun _ st => some {st with slot, tested := true})
    (flag_ok _ _) fun _ => writing (W := TemporalMove.Store) (fun st => {st with slot, tested := true})

def roundTrip (c : TemporalMove.Context) (m : Mode) (src first second : Key)
    (exp : Expected) : Step Unit :=
  (mode m).bind fun slot => (around c src first second).bind (commit c exp slot)

theorem roundTrip_ok : Updates sys (roundTrip c m src first second exp)
    (fun st => update c st (.roundTrip m src first second exp)) := by
  unfold roundTrip
  exact update_bind (more := fun slot st => do
    let v ← twice c st src first second
    guard (exp.ok c.p v)
    return {st with slot, tested := true}) (reading _ _) fun slot =>
      update_bind (more := fun v st => do
        guard (exp.ok c.p v)
        return {st with slot, tested := true}) around_ok fun _ => commit_ok

end JsProof.Test262.TemporalMoveComposition
