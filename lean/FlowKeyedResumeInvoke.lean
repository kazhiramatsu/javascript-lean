import FlowKeyedResumeGate

/-!
A completed receiver returns a fresh result without walking the table.
An open one resumes the current table at its saved index. The packet
is built first, then the receiver's own cursor is updated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedResumeComposition
open Values Objects Flow.Linear KeyedResume
open GeneratorMeta (V key)
open KeyedIterator (Iterator State View iterProto nextId method)
open KeyedTable (Brand bound)
open KeyedIteratorComposition (data ask ask_eq)
open Generator (Phase Located Valid)
open KeyedGate (Trace)
variable {s t : State} {x : String} {i : ObjectId} {v : V} {r : Receiver}
  {b : Brand} {g : Located Iterator} {out : Objects.Completion V} {form : Option View}
  {p : KeyedResume.Program} {a : Action} {xs ys : List Action} {strict : Bool}


abbrev AnswerPlan := Plan (Objects.Completion V)

def closedPlan : AnswerPlan :=
  (data.lift id (KeyedIteratorComposition.resultPlan .undef true)).bind fun v => .done (.normal v)

theorem closed_eq (s : State) : effect closedPlan s = some (closed s) := rfl

def advance (g : Located Iterator) : AnswerPlan :=
  .read fun s =>
  fetch (s.data.table g.context.owner) fun table =>
  insist (decide (table.kind = g.context.kind)) <|
  (KeyedWalk.advance table.entries g.context.cursor).bind fun scan =>
    (data.lift id (KeyedIteratorComposition.packet g.context scan)).bind fun v =>
    .read fun t =>
    .write (t.store g.address {g.context with cursor := scan.cursor}) (.done (.normal v))

theorem advance_eq (g : Located Iterator) (s : State) :
    effect (advance g) s = start s g := by
  rw [advance,effect,start]
  apply lookup_eq;intro table
  rw [test]
  apply continue_eq;intro _
  rw [Flow.Linear.sequence,KeyedWalk.advance_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.sequence,lift_eq,KeyedIteratorComposition.packet_eq]
  dsimp only [data,projection]
  cases KeyedIterator.pack s.data g.context (Keyed.advance table.entries g.context.cursor) <;> rfl

def applyNext (b : Brand) (v : V) : AnswerPlan := enter slot b v (fun _ => closedPlan) advance

theorem apply_eq (b : Brand) (v : V) (s : State) :
    effect (applyNext b v) s = invoke s b v :=
  enter_eq handlers b v s (fun _ => closedPlan) advance (fun _ => closed_eq s)
    (fun g => advance_eq g s)

theorem called : Trace (applyNext b v) s out t ↔ Called s b v (out,t) := by
  rw [Trace,trace_iff,apply_eq,invoke_iff]

theorem rejected : Trace (applyNext b v) s .typeError t ↔
    (¬ ∃ i it, v = .object i ∧ s.find i = some it ∧ it.kind = b) ∧ t = s :=
  called.trans KeyedResume.rejected

theorem preserved (ok : Trace (applyNext b v) s out t) :
    t.data.tables = s.data.tables := (called.mp ok).tables

end JsProof.Test262.KeyedResumeComposition
