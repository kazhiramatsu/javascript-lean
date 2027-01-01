import FlowTypedSearchOffset
import FlowSeries
import FlowLinearGuard

/-!
Planning checks whether the operand syntax is modeled. Invoking it
is a separate step, conditional on a positive internal length. The
projection of ordinary and detached integer-indexed operations must
hold for every getter dispatch, heap and numeric-key lookup budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}


structure Env where
  call : Calls Unit
  heap : Heap Unit
  fuel : Nat

def Env.back (env : Env) (a : Snapshot) := backing a env.call env.heap env.fuel

def Ready (a : Snapshot) (col : Column) (cb : Call) :=
  ∃ out, cb.start.plan = some out ∧
    ∀ env : Env, Snapshots (env.back a) (cb.problem col out) false

def task (env : Env) (a : Snapshot) (col : Column) (cb : Call) : Code Bool Answer :=
  fetch cb.start.plan fun out =>
    invoke (env.back a) (cb.problem col out) (offset a.record.capacity cb.start)

theorem task_iff {env : Env} (planned : cb.start.plan = some response) :
    Snapshots (env.back a) (cb.problem col response) false ∧
    Trace (task env a col cb) false cb.expected.answer host ↔
      Invoked (env.back a) (cb.problem col response) false (cb.expected.answer,host) := by
  rw [task,planned,fetch]
  apply invoke_iff
  rw [offset_eq,planned]
  rfl

theorem proved_iff :
    Ready a col cb ∧ (∀ env, Trace (task env a col cb) false cb.expected.answer host) ↔
      cb.Proved host col a := by
  constructor
  · rintro ⟨⟨out,avail,snap⟩,runs⟩
    exact ⟨Needle.ready _ _,out,converted avail,fun get h fuel =>
      (task_iff avail).mp ⟨snap ⟨get,h,fuel⟩,runs _⟩⟩
  · rintro ⟨_,out,valid,all⟩
    have each : ∀ env : Env, Snapshots (env.back a) (cb.problem col out) false ∧
        Trace (task env a col cb) false cb.expected.answer host :=
      fun env => (task_iff (planned valid)).mpr (all env.call env.heap env.fuel)
    exact ⟨⟨out,planned valid,fun env => (each env).1⟩,fun env => (each env).2⟩

def assertion (env : Env) (a : Snapshot) (col : Column) (cb : Call) : Code Bool Unit :=
  (task env a col cb).bind fun observed =>
    Flow.Linear.require (observed = cb.expected.answer) (.done ())

theorem assertion_iff {env : Env} {before : Bool} :
    Trace (assertion env a col cb) before () host ↔ Trace (task env a col cb) before cb.expected.answer host := by
  rw [Trace,assertion,Flow.VM.execution_iff,Flow.Runs.bind_iff,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨_,_,ran,last⟩
    obtain ⟨rfl,done⟩ := require_iff.mp last
    cases done
    exact ran
  · intro ran; exact ⟨_,_,ran,require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.TypedSearchComposition
