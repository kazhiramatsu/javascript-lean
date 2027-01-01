import FlowAsyncClassAllStart

/-! The final audit observes both chains and each allocated capability.
    A completion token is generated only after quiescence. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

variable {s t : Machine} {p : AsyncClassAll.Program} {m : System}

def guardStep {A : Type} (b : Bool) (next : Code A) : Code A :=
  if b then next else .blocked "incomplete Promise.all"

theorem guard_iff {A : Type} {b : Bool} {next : Code A} {x : A} :
    Runs m (guardStep b next) s x t ↔ b = true ∧ Runs m next s x t := by
  cases b with
  | false =>
    constructor
    · intro bad; cases bad
    · rintro ⟨bad,_⟩; cases bad
  | true => exact ⟨fun ok => ⟨rfl,ok⟩,And.right⟩

def fulfilled (l : Ledger) (i : Nat) : Bool :=
  match l.lookup i with
  | some (.settled (.fulfilled _)) => true
  | _ => false

def capabilities (ids : List Nat) (history : List Turn) : Code (List Turn) :=
  match ids with
  | [] => .done history
  | i::more => .read fun w =>
      guardStep (fulfilled w.active.ledger i) (capabilities more history)

theorem capabilities_iff {ids : List Nat} {history seen : List Turn} :
    Runs m (capabilities ids history) s seen t ↔
      ids.all (fulfilled s.active.ledger) = true ∧ history = seen ∧ s = t := by
  induction ids with
  | nil => rw [capabilities,Runs.done_iff,List.all_nil,and_iff_right rfl]
  | cons i ids ih =>
    rw [capabilities,Runs.read_iff,guard_iff,ih,List.all_cons,Bool.and_eq_true,and_assoc]

def terminal (p : AsyncClassAll.Program) (history : List Turn) : Code (List Turn) :=
  guardStep (history.map phase == p.order) <|
    .read fun w =>
      guardStep (w.active.checked == some true) <|
      guardStep (w.active.reported == some true) <|
      guardStep w.active.ledger.queue.isEmpty <|
      guardStep w.active.ledger.unhandled.isEmpty <|
      guardStep (w.outside.all AsyncElements.Queue.complete) <|
        capabilities (List.range w.active.ledger.fresh) history

theorem terminal_iff {history seen : List Turn} :
    Runs m (terminal p history) s seen t ↔
      history.map phase = p.order ∧ s.complete = true ∧ history = seen ∧ s = t := by
  rw [terminal,guard_iff,beq_iff_eq,Runs.read_iff,guard_iff,guard_iff,guard_iff,
    guard_iff,guard_iff,capabilities_iff,Machine.complete]
  simp only [Bool.and_eq_true,and_assoc]
  rfl

def Execution (p : AsyncClassAll.Program) (last : Machine) : Prop :=
  Flow.VM.Trace (expansion p.expected)
    (Flow.VM.start ((start p).bind fun _ => Flow.Series.compile (step p.expected) p.order) initial)
    (Flow.VM.start (.done ()) last)

theorem run_iff : p.run = some t ↔ Execution p t := by
  rw [AsyncClassAll.Program.run,Execution,Flow.VM.execution_iff,Runs.bind_iff]
  constructor
  · intro run
    obtain ⟨u,launch,steps⟩ := AsyncElements.bindSome run
    exact ⟨(),u,(start_exact active_fits).mpr launch,
      Flow.VM.execution_iff.mp (segment_iff.mpr ((AsyncClassAll.drain_iff _ _ _ _).mp steps))⟩
  · rintro ⟨⟨⟩,u,launch,steps⟩
    rw [(start_exact active_fits).mp launch]
    exact (AsyncClassAll.drain_iff _ _ _ _).mpr (segment_iff.mp (Flow.VM.execution_iff.mpr steps))

theorem execution_iff : Execution p t ↔ p.Execution t :=
  run_iff.symm.trans (p.run_iff _)

end JsProof.Test262.AsyncClassAllComposition
