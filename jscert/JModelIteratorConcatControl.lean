import JModelIteratorConcatScan

/-!
A yielded value and exhaustion each allocate one fresh iterator result after setting the phase. A failed step or close sets completed without appending a result object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatPlan
open Test262 Objects
open Assignment.Closing (Hooks)
open Iteration (Record Move)
open Iteration.Concat (Input)
open Iteration.Helper (Cell Memory Segment Answer Request phase finish finishClose completed Yielded)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq)
variable {S : Type}

abbrev Reply := List Input × Objects.Completion Objects.Value

def output (p : ObjectId) (is : List Input) (v : Objects.Value) (done : Bool) :
    Code (Memory S) Reply :=
  .read fun h =>
    let (i,t) := h.allocate (IteratorResult.object p v done)
    .write t (.done (is,.normal (.object i)))

def settle (p : ObjectId) : Batch → Code (Memory S) Reply
  | (is,.normal (some y)) => .read fun h =>
    .write (phase h (.suspendedYield y.inner)) (output p is y.value false)
  | (is,.normal none) => .read fun h =>
    .write (phase h .completed) (output p is .undef true)
  | (is,.typeError) => .read fun h => .write (phase h .completed) (.done (is,.typeError))
  | (is,.throwValue e) => .read fun h => .write (phase h .completed) (.done (is,.throwValue e))

theorem settled (p : ObjectId) (is : List Input) (y : Objects.Completion (Option Yielded))
    (h : Memory S) :
    effect (settle p (is,y)) h = some (pack (is,finish p (y,h))) := by
  cases y with
  | normal y => cases y <;> rfl
  | _ => rfl

theorem emitted (p : ObjectId) {job : Code (Memory S) Batch} {h : Memory S}
    {steps : Option (Iteration.Concat.Chunk S)} (run : effect job h = steps.map pack) :
    effect (job.bind (settle p)) h =
      (steps.map (Iteration.Concat.emit p)).map pack := by
  rw [sequence,run]
  cases steps with
  | none => rfl
  | some chunk =>
    obtain ⟨is,y,t⟩ := chunk
    exact settled p is y t

def leave (ops : Hooks (Cell S)) (p : ObjectId) (r : Record) :
    Code (Memory S) Reply :=
  (IteratorReturn.close ops r.iterator (.normal ())).bind fun answer =>
    settle p ([],answer.map (fun _ => none))

theorem leave_eq (ops : Hooks (Cell S)) (p : ObjectId) (r : Record) (h : Memory S) :
    effect (leave ops p r) h =
      ((Assignment.Closing.close ops h r.iterator (.normal ())).map
        fun z => (([] : List Input),finishClose p z)).map pack := by
  rw [leave,sequence,IteratorReturn.close_eq]
  cases Assignment.Closing.close ops h r.iterator (.normal ()) with
  | none => rfl
  | some z =>
    obtain ⟨result,t⟩ := z
    exact settled p [] (result.map fun _ => none) t

theorem leave_iff {ops : Hooks (Cell S)} {p : ObjectId} {r : Record}
    {h t : Memory S} {rest : List Input} {v : Objects.Completion Objects.Value} :
    Ends (leave ops p r) h (rest,v) t ↔
      rest = [] ∧ ∃ z, Assignment.Closing.Closed ops h r.iterator (.normal ()) z ∧
        finishClose p z = (v,t) := by
  rw [relation,Flow.Linear.runs_iff,leave_eq,packed]
  constructor
  · intro seen
    obtain ⟨z,close,eq⟩ := Assign.map_some seen
    exact ⟨(congrArg Prod.fst eq).symm,z,Assignment.Closing.close_iff.mp close,congrArg Prod.snd eq⟩
  · rintro ⟨rfl,z,closed,eq⟩
    rw [Assignment.Closing.close_iff.mpr closed,Option.map,eq]

end JsProof.JSCert.Registered.ConcatPlan
