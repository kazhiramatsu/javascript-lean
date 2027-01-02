import FlowKeyedIteratorCommands
import Test262KeyedResume

/-!
The default symbol and named views resolve through the receiver
before allocating a distinct object. The collection's own owner ID
and the canonical view are saved in its internal iterator record.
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
variable {s t : State} {x : String} {i id : ObjectId} {v : V} {r : Receiver}
  {b : Brand} {g : Located Iterator} {out : Objects.Completion V} {form : Option View}
  {p : KeyedResume.Program} {a : Action} {xs ys : List Action} {strict : Bool}


abbrev Plan := Code State

def query {A B S : Type} (q : Query.Op A) (thenDo : A → Code S B) : Code S B :=
  (isolate () q).bind fun hit => thenDo hit.1

theorem query_eq {A B S : Type} (q : Query.Op A) (thenDo : A → Code S B) (s : S) :
    effect (query q thenDo) s = (Query.eval q >>= fun a => effect (thenDo a) s) := by
  rw [query,Flow.Linear.sequence,isolate_eq,Query.result]
  cases Query.eval q <;> rfl

def install (it : Iterator) : Plan ObjectId :=
  .read fun s =>
    let (i,h) := s.data.heap.allocate (Boxing.blank (iterProto it.kind))
    .write {s with data := {s.data with heap := h}} <|
    .read fun t => .write (t.store i it) (.done i)

theorem install_eq (it : Iterator) (s : State) :
    effect (install it) s = some (allocate s it) := rfl

def spawnPlan (id : ObjectId) (form : Option View) : Plan ObjectId :=
  .read fun s =>
  fetch (s.data.table id) fun table =>
  insist (decide (table.kind.weak = false)) <|
    let view := select table.kind form
    query (KeyedTableComposition.expect s.data.heap id (property form)
      (.object (method table.kind view))) fun _ =>
      install ⟨id,table.kind,view,.openAt 0⟩

theorem spawn_eq (id : ObjectId) (form : Option View) (s : State) :
    effect (spawnPlan id form) s = spawn s id form := by
  rw [spawnPlan,effect,spawn]
  apply lookup_eq;intro table
  rw [test]
  apply continue_eq;intro _
  rw [query_eq,KeyedTableComposition.expect_eq]
  apply continue_eq;intro _;exact install_eq ..

theorem spawn_iff : Trace (spawnPlan id form) s i t ↔ Spawned s id form i t := by
  rw [Trace,trace_iff,spawn_eq,KeyedResume.spawn_iff]

end JsProof.Test262.KeyedResumeComposition
