import FlowClassArrayForwardVisit

/-! An observation follows the call on its exit heap. Conjunction
    may stop before the next method, while the sequence form reads
    any captured outer binding after the last effects. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)
open Flow.Callback.Entry (includeHeap Account Change)
open FrameComposition (MachineCode World)

def observe (v : V) : Observation → Code V
  | .value => .done v
  | .negated => .done (ArrayCallback.boolean (!ArrayCallback.truth v))
  | .equals x => fetch (DescriptorScripts.scalarValue x) fun y =>
    .done (ArrayCallback.boolean (ArrayScripts.strict v y))
  | .length n => match v with
    | .object i => (field i Assign.lengthKey).bind fun len =>
      .done (ArrayCallback.boolean (ArrayScripts.strict len (ArrayCallback.indexValue n)))
    | _ => .blocked "missing length receiver"

theorem observe_reads (v test h) : Reads h (observe v test) (test.apply h v) := by
  cases test with
  | value | negated => rfl
  | equals x =>
    rw [observe,Observation.apply]
    apply Reads.fetch
    intro _
    rfl
  | length n =>
    cases v with
    | object i => exact (field_reads i Assign.lengthKey h).map
    | _ => rfl

def part (strict : Bool) (fs : Table) (m : ArgumentScripts.Frame) (p : Part) :
    MachineCode V :=
  (call strict fs m p.call).bind fun
  | .normal v => includeHeap (observe v p.observe)
  | _ => .blocked "unexpected abrupt method"

theorem part_exact (strict fs m p h) :
    Account (FrameComposition.run strict) h (part strict fs m p) (p.eval strict fs m h) := by
  rw [part,Part.eval]
  apply (called strict fs m p.call h).bind
  intro outcome t
  cases outcome with
  | normal v =>
    apply Account.localStep
    rw [observe_reads v p.observe t]
    dsimp only
    cases p.observe.apply t v <;> rfl
  | _ => exact Account.blocked _

def rest (strict : Bool) (fs : Table) (m : ArgumentScripts.Frame) (v : V) :
    List Part → MachineCode V
  | [] => .done v
  | p :: ps =>
    if !ArrayCallback.truth v then .done v else
      (part strict fs m p).bind fun x => rest strict fs m x ps

theorem rest_exact (strict fs m v h ps) :
    Account (FrameComposition.run strict) h (rest strict fs m v ps)
      (ForwardScripts.sequence strict fs m v h ps) := by
  induction ps generalizing h v with
  | nil => exact Account.pure
  | cons p ps ih =>
    rw [rest,ForwardScripts.sequence]
    cases ArrayCallback.truth v with
    | false => exact Account.pure
    | true => exact (part_exact strict fs m p h).bind ih

def outer : Option String → Code V
  | none => .done .undef
  | some name => .read fun h => fetch (FrameScripts.lookup h name) .done

theorem outer_effect (name h) :
    effect (outer name) h = (do return (← outerValue h name,h)) := by
  cases name with
  | none => rfl
  | some name =>
    rw [outer,effect,outerValue]
    cases FrameScripts.lookup h name <;> rfl

def returned (strict : Bool) (fs : Table) (m : ArgumentScripts.Frame) : Return → MachineCode V
  | .expression first ps => (part strict fs m first).bind fun v => rest strict fs m v ps
  | .sequence method name => (call strict fs m method).bind fun
    | .normal _ => includeHeap (outer name)
    | _ => .blocked "unexpected abrupt sequence"

theorem returned_exact (strict fs m ret h) :
    Account (FrameComposition.run strict) h (returned strict fs m ret) (ret.eval strict fs m h) := by
  cases ret with
  | expression first ps =>
    rw [returned,Return.eval]
    exact (part_exact strict fs m first h).bind fun v t => rest_exact strict fs m v t ps
  | sequence method name =>
    rw [returned,Return.eval]
    apply (called strict fs m method h).bind
    intro outcome t
    cases outcome with
    | normal => exact Account.localStep (outer_effect name t)
    | _ => exact Account.blocked _

theorem returns {strict fs m ret h v t} (log : Log) :
    (∃ seen, Runs (runtime strict) (returned strict fs m ret) ⟨h,log⟩ v ⟨t,seen⟩) ↔
      Returned strict fs m h ret v t :=
  (returned_exact strict fs m ret h log v t).trans returned_iff

end JsProof.Test262.ForwardScripts.ForwardFlow
