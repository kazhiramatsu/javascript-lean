import FlowKeyedResumeInvoke

/-!
Read next and, for explicit calls, Function.prototype.call before
evaluating any receiver expression. Validate and run the method in
the resulting state, which may contain a freshly created iterator.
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


def receiver (x : String) (i : ObjectId) : Receiver → Plan V
  | .implicitThis | .same => .done (.object i)
  | .value a => data.lift id (KeyedTableComposition.atom a)
  | .other form =>
    .read fun s =>
    fetch (bound s.data x) fun owner =>
    (spawnPlan owner form).bind fun j => .done (.object j)

theorem receiver_eq (x : String) (i : ObjectId) (r : Receiver) (s : State) :
    effect (receiver x i r) s = argument s x i r := by
  cases r with
  | implicitThis | same => rfl
  | value a =>
    rw [receiver,lift_eq,KeyedTableComposition.atom_eq,argument]
    dsimp only [data,projection]
    cases KeyedTable.value s.data a <;> rfl
  | other form =>
    rw [receiver,effect,argument]
    apply lookup_eq;intro owner
    rw [Flow.Linear.sequence,spawn_eq];rfl

theorem argument_iff :
    Trace (receiver x i r) s v t ↔ Argument s x i v t r := by
  rw [Trace,trace_iff,receiver_eq,KeyedResume.argument_iff]

def methodPlan (s : State) (i : ObjectId) (b : Brand) (r : Receiver) : Query.Op Unit :=
  (KeyedTableComposition.expect s.data.heap i (key "next") (.object (nextId b))).bind fun _ =>
  if explicit r then
    KeyedTableComposition.expect s.data.heap (nextId b) (key "call") (.object KeyedTable.callId)
  else .done ()

theorem method_eq (s : State) (i : ObjectId) (b : Brand) (r : Receiver) :
    Query.eval (methodPlan s i b r) = resolve s i b r := by
  rw [methodPlan,Query.bind,KeyedTableComposition.expect_eq,resolve]
  apply continue_eq;intro _
  split
  · exact KeyedTableComposition.expect_eq ..
  · rfl

def call (x : String) (r : Receiver) : AnswerPlan :=
  .read fun s =>
  fetch (bound s.data "iterator") fun i =>
  fetch (s.find i) fun it =>
  query (methodPlan s i it.kind r) fun _ =>
  (receiver x i r).bind (applyNext it.kind)

theorem call_eq (x : String) (r : Receiver) (s : State) :
    effect (call x r) s = dispatch s x r := by
  rw [call,effect,dispatch]
  apply lookup_eq;intro i
  apply lookup_eq;intro it
  rw [query_eq,method_eq];apply continue_eq;intro _
  rw [Flow.Linear.sequence,receiver_eq]
  apply continue_eq;rintro ⟨v,t⟩;exact apply_eq ..

theorem dispatched : Trace (call x r) s out t ↔ Dispatched s x r (out,t) := by
  rw [Trace,trace_iff,call_eq,dispatch_iff]

end JsProof.Test262.KeyedResumeComposition
