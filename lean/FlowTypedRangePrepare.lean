import FlowTypedRangePort

/-! Stop at the first abnormal conversion. In particular, rechecking
the receiver after a zero-length copy is not observable. The fill
variant rechecks even when the requested range is empty. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedRanges
open Objects (Heap Outcome)
open Objects.TypedArrays
open Objects.TypedArrays.Ranges (Ops Request Commit)
open Objects.ArrayRange (Copy)
open Objects.ArrayEdit (relative)
open Objects.ArraySearch (truncate)
open Linear (Code effect sequence continue_eq)
open Values (Number Datum)
open Test262.TypedPrimitiveComposition (after after_effect)
variable {S : Type} {port : Port S} {ops : Ops S} {h t : Heap S}
  {q : Request} {out : Objects.Completion Command}

def interval (port : Port S) (n : Nat) (a b : Objects.Value)
    (finish : Nat → Nat → Action S Command) : Action S Command :=
  after (port.number a) fun first => after (endAt port n b) (finish (index n first))

theorem interval_effect (m : Models port ops) (n : Nat) (a b : Objects.Value)
    {finish : Nat → Nat → Action S Command} {commit : Commit S}
    (ok : ∀ i j u, effect (finish i j) u = commit i j u) (h : Heap S) :
    effect (interval port n a b finish) h = Ranges.interval ops n h a b commit := by
  unfold interval Ranges.interval
  apply after_effect (m.number a h)
  intro x u
  exact after_effect (endAt_effect m n b u) (ok (index n x))

def convert (port : Port S) (n : Nat) : Request → Action S Command
  | .copyWithin x a b =>
    after (port.number x) fun d => interval port n a b (revisit port n (index n d))
  | .fill x a b =>
    after (port.scalar x) fun v =>
      interval port n a b fun s e => checked port (fun len => .fill v s (min e len))

theorem convert_effect (m : Models port ops) (n : Nat) (q : Request) (h : Heap S) :
    effect (convert port n q) h = Ranges.convert ops n h q := by
  cases q with
  | copyWithin x a b =>
    rw [convert,Ranges.convert]
    apply after_effect (m.number _ _)
    intro d u
    exact interval_effect m n a b (revisit_effect m n (index n d)) u
  | fill x a b =>
    rw [convert,Ranges.convert]
    apply after_effect (m.scalar _ _)
    intro v u
    exact interval_effect m n a b (fun _ _ => checked_effect m _) u

def prepare (port : Port S) (q : Request) : Action S Command :=
  validate port fun n => convert port n q

theorem prepare_effect (m : Models port ops) (q : Request) (h : Heap S) :
    effect (prepare port q) h = Ranges.prepare ops h q := by
  rw [prepare,validate_effect m,Ranges.prepare]
  cases ops.check h with
  | none => rfl
  | some n => exact convert_effect m n q h

theorem prepare_iff (m : Models port ops) :
    VM.Trace Linear.expansion (VM.start (prepare port q) h) (VM.start (.done out) t) ↔
      Ranges.Runs ops h q (out,t) := by
  rw [Linear.trace_iff,prepare_effect m,Ranges.runs_iff]

theorem joined {A : Type} {post : Objects.Completion Command → Code (Heap S) A} {x : A}
    (m : Models port ops) :
    VM.Trace Linear.expansion (VM.start ((prepare port q).bind post) h) (VM.start (.done x) t) ↔
      ∃ result u, Ranges.Runs ops h q (result,u) ∧
        VM.Trace Linear.expansion (VM.start (post result) u) (VM.start (.done x) t) := by
  rw [VM.execution_iff,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr (VM.execution_iff.symm.trans (prepare_iff m)) VM.execution_iff.symm

theorem invalid (m : Models port ops) (no : ops.check h = none) (q : Request) :
    Runs Linear.machine (prepare port q) h .typeError h :=
  VM.execution_iff.mp ((prepare_iff m).mpr (.invalid no))

end JsProof.Flow.TypedRanges
