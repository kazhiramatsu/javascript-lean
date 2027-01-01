import FlowTypedIndexRealmAction

/-! First evaluate the reserved descriptors. The host changes only the
capacity of this view, once, and then the detached calls run in order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexRealmComposition
open TypedArrayIndexRealm
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
open Flow.Linear.Query (eval)
variable {live a : Snapshot} {key : Key} {d : Descriptor} {S : Type}
variable {e : Env S} {prior : Register} {xs : List Operation}
  {tickets : List (Operation × Register)}

def perform (e : Env S) (a : Snapshot) (t : Operation × Register) :=
  action e a t.1 t.2

theorem collect_cons {op : Operation} :
    eval (collect live prior (op :: xs)) = some tickets ↔
    ∃ next tail, eval (reserve live prior op) = some next ∧
      eval (collect live next xs) = some tail ∧ tickets = (op,next) :: tail := by
  rw [collect,Flow.Linear.Query.bind]
  constructor
  · intro run
    obtain ⟨next,first,more⟩ := Objects.Assign.bind_some_iff.mp run
    rw [Flow.Linear.Query.bind] at more
    obtain ⟨tail,steps,done⟩ := Objects.Assign.bind_some_iff.mp more
    cases done
    exact ⟨_,_,first,steps,rfl⟩
  · rintro ⟨next,tail,first,steps,rfl⟩
    refine Objects.Assign.bind_some_iff.mpr ⟨next,first,?_⟩
    rw [Flow.Linear.Query.bind]
    exact Objects.Assign.bind_some_iff.mpr ⟨tail,steps,rfl⟩

theorem sequence_iff (ok : Valid live prior) (off : a.record.capacity = .detached) :
    (∃ ts, eval (collect live prior xs) = some ts ∧
      Flow.Runs machine (Flow.Series.compile (perform e a) ts) () () ()) ↔
    Observations live a xs := by
  induction xs generalizing prior with
  | nil =>
    constructor
    · intro _; exact .nil
    · intro _; exact ⟨[],rfl,.done⟩
  | cons op rest ih =>
    constructor
    · rintro ⟨ts,prepared,run⟩
      obtain ⟨next,tail,first,steps,rfl⟩ := collect_cons.mp prepared
      obtain ⟨⟨⟩,read,more⟩ := Flow.Series.cons.mp run
      exact .next ((answer_iff (e := e) ok off).mp
        ⟨next,first,Flow.Linear.Query.trace.mp (Flow.VM.execution_iff.mpr read)⟩)
          ((ih (valid_next ok first)).mp ⟨tail,steps,more⟩)
    · intro answers
      cases answers with
      | next first more =>
        obtain ⟨next,reserved,read⟩ := (answer_iff (e := e) ok off).mpr first
        obtain ⟨tail,steps,run⟩ := (ih (valid_next ok reserved)).mpr more
        exact ⟨_,collect_cons.mpr ⟨next,tail,reserved,steps,rfl⟩,Flow.Series.cons.mpr
          ⟨(),Flow.VM.execution_iff.mp (Flow.Linear.Query.trace.mpr read),run⟩⟩

def detach (x : Snapshot) : Snapshot :=
  {x with record := {x.record with capacity := .detached}}

def execute (e : Env S) (xs : List Operation) : Code Snapshot Unit := .read fun start =>
  Flow.Linear.ask (collect start none xs) fun ts =>
    .write (detach start) <| .read fun view =>
      Flow.Linear.ask (Flow.Series.compile (perform e view) ts) fun _ => .done ()

theorem execute_iff :
    Flow.VM.Trace expansion (Flow.VM.start (execute e xs) live) (Flow.VM.start (.done ()) a) ↔
    a = detach live ∧ Observations live (detach live) xs := by
  rw [Flow.VM.execution_iff,execute,Flow.Runs.read_iff,Flow.Linear.ask_iff]
  constructor
  · rintro ⟨ts,prepared,rest⟩
    obtain ⟨⟨⟩,run,done⟩ := Flow.Linear.ask_iff.mp (Flow.Runs.read_iff.mp
      (Flow.Runs.write_iff.mp rest))
    cases done
    exact ⟨rfl,(sequence_iff (e := e) (prior := none) trivial rfl).mp
      ⟨ts,Flow.Linear.Query.trace.mp prepared,Flow.VM.execution_iff.mp run⟩⟩
  · rintro ⟨rfl,obs⟩
    obtain ⟨ts,prepared,run⟩ := (sequence_iff (e := e) (prior := none) trivial rfl).mpr obs
    exact ⟨ts,Flow.Linear.Query.trace.mpr prepared,.write (.read
      (Flow.Linear.ask_iff.mpr ⟨(),Flow.VM.execution_iff.mpr run,.done⟩))⟩

end JsProof.Test262.TypedArrayIndexRealmComposition
