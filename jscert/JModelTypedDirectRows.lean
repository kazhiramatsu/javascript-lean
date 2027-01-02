import JModelTypedDirectView
import FlowSeries

/-!
BigInt rows select an input index independently of the destination.
Each row reuses the preceding bytes, writes index zero and checks
both the new value and the descriptor read from the same bytes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedDirectRows
open Test262 Objects Objects.TypedArrays
open Test262.TypedArrayDirectWrite
open TypedArrayStates (target targetId)
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
open TypedReceiver (through indexed)
open TypedArrayIndexComposition (descriptor descriptor_eq)
open TypedArrayWrite (State Mutation)
variable {p : TypedArrayDirectWrite.Series} {le : Bool}
  {h t : TypedArrayWrite.State Unit} {r : Row} {z : Int}

def send (p : TypedArrayDirectWrite.Series) (le : Bool) (hook : TypedArrayWrite.Primitive Unit)
    (call : Calls Unit) (z : Int) :=
  through (p.view le) firstKey
    (indexed hook call (p.view le) firstKey (.primitive (.big z)) target) 1 targetId

def Write (p : TypedArrayDirectWrite.Series) (le : Bool) (h : TypedArrayWrite.State Unit)
    (r : Row) (z : Int) (t : TypedArrayWrite.State Unit) :=
  item p.values r.source = some z ∧ Mutation (p.view le) h .posZero (.big z) t ∧
  (∀ hook call, Ends (send p le hook call z) h (.normal true) t) ∧
  ((p.view le).snapshot t).value 0 = .primitive (.big r.expected) ∧
  Ends (descriptor ((p.view le).snapshot t) .posZero) ()
    (some (.fresh (.primitive (.big r.expected)))) ()

theorem write_iff : Write p le h r z t ↔ Wrote p le h r z t := by
  unfold Write Ends
  rw [Flow.Linear.Query.trace,descriptor_eq,Option.some.injEq]
  exact ⟨fun ⟨select,typed,called,seen,own⟩ =>
      ⟨select,typed,fun f c => TypedReceiver.send_iff.mp (called f c),seen,own⟩,
    fun w => ⟨w.select,w.typed,fun f c => TypedReceiver.send_iff.mpr (w.dispatch f c),
      w.read,w.own⟩⟩

def command (p : TypedArrayDirectWrite.Series) (le : Bool) (hook : TypedArrayWrite.Primitive Unit)
    (call : Calls Unit) (r : Row) : Code (TypedArrayWrite.State Unit) Unit :=
  Flow.Linear.fetch (item p.values r.source) fun z =>
    (send p le hook call z).bind fun result =>
      Flow.Linear.require (result = .normal true) <| .read fun t =>
        let a := (p.view le).snapshot t
        Flow.Linear.require (a.value 0 = .primitive (.big r.expected)) <|
          Flow.Linear.ask (descriptor a .posZero) fun d =>
            Flow.Linear.require (d = some (.fresh (.primitive (.big r.expected)))) (.done ())

theorem command_run (ok : Write p le h r z t)
    (hook : TypedArrayWrite.Primitive Unit) (call : Calls Unit) :
    Ends (command p le hook call r) h () t := by
  obtain ⟨select,_,sent,seen,own⟩ := ok
  rw [command,select,Flow.Linear.fetch,AsyncMachine.bind]
  refine ⟨_,_,sent hook call,?_⟩
  rw [AsyncMachine.relation,Flow.Linear.require_iff]
  refine ⟨rfl,?_⟩
  rw [Flow.Runs.read_iff]
  refine Flow.Linear.require_iff.mpr ⟨seen,Flow.Linear.ask_iff.mpr ⟨_,own,?_⟩⟩
  exact Flow.Linear.require_iff.mpr ⟨rfl,.done⟩

def Steps (p : TypedArrayDirectWrite.Series) (le : Bool) :
    TypedArrayWrite.State Unit → List Row → TypedArrayWrite.State Unit → Prop
  | s,[],u => s = u
  | s,x::xs,u => ∃ v t, Write p le s x v t ∧ Steps p le t xs u

theorem steps_iff : Steps p le h rows t ↔ Replay p le h rows t := by
  induction rows generalizing h with
  | nil =>
    rw [Steps]
    exact ⟨fun eq => eq ▸ .nil,fun done => by cases done; rfl⟩
  | cons x xs ih =>
    rw [Steps]
    constructor
    · rintro ⟨v,u,w,m⟩
      exact .next (write_iff.mp w) (ih.mp m)
    · intro ok
      cases ok with
      | next one rest => exact ⟨_,_,write_iff.mpr one,ih.mpr rest⟩

theorem sequence (ran : Steps p le h rows t)
    (hook : TypedArrayWrite.Primitive Unit) (call : Calls Unit) :
    Ends (Flow.Series.compile (command p le hook call) rows) h () t := by
  rw [AsyncMachine.relation]
  induction rows generalizing h with
  | nil => exact Flow.Series.empty.mpr ran
  | cons x xs ih =>
    obtain ⟨value,u,w,m⟩ := ran
    exact Flow.Series.cons.mpr ⟨_,AsyncMachine.relation.mp (command_run w hook call),ih m⟩

end JsProof.JSCert.Registered.TypedDirectRows
