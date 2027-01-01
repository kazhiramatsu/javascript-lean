import FlowBufferSpeciesCopy
import FlowLinearGuard

/-!
The visible history omits property writes but keeps every checked
constructor result. Function evaluation reads the actual successor
heap and rejects a mismatch before the next statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferSpeciesComposition
open Values Objects Objects.Buffers Objects.Buffers.Slice Flow.Linear BufferSpecies
open DataViewFlow (Trace)
variable {p : BufferSpecies.Program} {h t u : Slice.Store} {k : Place} {v : Objects.Value}
  {s strict : Bool} {length : Nat} {w : Window} {body : Body} {result : Slice.Result}
  {xs ys : List Action} {log : List Slice.Result}


def action (p : BufferSpecies.Program) : Action → Code Memory (Option Slice.Result)
  | .write key v => (objects.lift id (assign key v)).bind fun _ => .done none
  | .observe test =>
    (transfer p.shared p.length p.window p.body).bind fun r => .read fun h =>
      Flow.Linear.require (accepts p.shared h.1 r test = true) (.done (some r))

variable {bytes after : Bytes} {event : Option Slice.Result} {test : Expect}

theorem write_iff :
    Trace (action p (.write k v)) (h,bytes) event (t,after) ↔
      Wrote k v h t ∧ event = none ∧ after = bytes := by
  rw [Trace,Flow.VM.execution_iff,action,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,first,last⟩
    cases last
    obtain ⟨ok,eq⟩ := (lift_iff objects).mp first
    exact ⟨assigned.mp (Flow.VM.execution_iff.mpr ok),rfl,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨ok,rfl,rfl⟩
    exact ⟨(),(t,after),(lift_iff objects).mpr
      ⟨Flow.VM.execution_iff.mp (assigned.mpr ok),rfl⟩,.done⟩

theorem observe_iff :
    Trace (action p (.observe test)) (h,bytes) event (t,after) ↔
    ∃ result, event = some result ∧
      Invoked p.shared p.length p.window p.body h (result,t) ∧
      accepts p.shared t result test = true ∧ after = commit p.window bytes result := by
  rw [Trace,Flow.VM.execution_iff,action,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,⟨mid,data⟩,first,last⟩
    obtain ⟨ok,eq⟩ := transfer_iff.mp (Flow.VM.execution_iff.mpr first)
    obtain ⟨testOK,done⟩ := require_iff.mp (Flow.Runs.read_iff.mp last)
    cases done
    exact ⟨r,rfl,ok,testOK,eq⟩
  · rintro ⟨r,rfl,ok,testOK,rfl⟩
    exact ⟨r,_,Flow.VM.execution_iff.mp (transfer_iff.mpr ⟨ok,rfl⟩),
      .read (require_iff.mpr ⟨testOK,.done⟩)⟩

def statements (p : BufferSpecies.Program) := DataViewFlow.scriptPlan (action p)

def written (w : Window) : List Slice.Result → Bytes → Bytes
  | [],d => d
  | x::xs,d => written w xs (commit w d x)

theorem append :
    Trace (statements p (xs ++ ys)) (h,bytes) log (t,after) ↔
    ∃ a mid b, Trace (statements p xs) (h,bytes) a mid ∧
      Trace (statements p ys) mid b (t,after) ∧ log = a ++ b :=
  DataViewFlow.split

theorem sound (done : Trace (statements p xs) (h,bytes) log (t,after)) :
    Steps p xs h (log,t) ∧ after = written p.window log bytes := by
  induction xs generalizing h bytes log with
  | nil =>
    obtain ⟨rfl,eq⟩ := DataViewFlow.empty.mp done
    cases eq
    exact ⟨.done,rfl⟩
  | cons a xs ih =>
    obtain ⟨event,⟨u,d⟩,tail,first,last,rfl⟩ := DataViewFlow.next.mp done
    obtain ⟨rest,same⟩ := ih last
    cases a with
    | write k v =>
      obtain ⟨updated,rfl,rfl⟩ := write_iff.mp first
      exact ⟨.write updated rest,same⟩
    | observe test =>
      obtain ⟨r,rfl,call,ok,rfl⟩ := observe_iff.mp first
      exact ⟨.observe call ok rest,same⟩

theorem complete {out : List Slice.Result × Store} (done : Steps p xs h out) (bytes : Bytes) :
    Trace (statements p xs) (h,bytes) out.1 (out.2,written p.window out.1 bytes) := by
  induction done generalizing bytes with
  | done => exact DataViewFlow.empty.mpr ⟨rfl,rfl⟩
  | write wrote _ ih =>
    exact DataViewFlow.next.mpr ⟨none,_,_,write_iff.mpr ⟨wrote,rfl,rfl⟩,ih bytes,rfl⟩
  | observe call ok _ ih =>
    exact DataViewFlow.next.mpr ⟨_,_,_,observe_iff.mpr ⟨_,rfl,call,ok,rfl⟩,ih _,rfl⟩

theorem statements_iff : Trace (statements p xs) (h,bytes) log (t,after) ↔
    Steps p xs h (log,t) ∧ after = written p.window log bytes :=
  ⟨sound,fun ⟨ok,eq⟩ => eq.symm ▸ complete ok bytes⟩

end JsProof.Test262.BufferSpeciesComposition
