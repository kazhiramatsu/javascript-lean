import FlowResizeBorrowedSliceInvoke
import FlowTypedRABSequenceMutate
import FlowLinearPaired
import Test262IteratorSavedSliceStage

/-! Each invocation of slice starts from a distinct modeled result
heap. A saved binding contains both the result address and that heap.
Rechecks inspect the saved heap, independent of later view changes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RetainedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image Name owner extent)
open IteratorRegrow (Views)
open IteratorSavedSlice (Query Saved install)
open IteratorStable (Action Mutation empty)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.DataViews (zeros)
open Flow.Linear (isolate isolate_iff)
open TypedResizeComposition (snapshot snapshot_iff)
open BorrowedSlice (Measured measured_iff Probe probe_iff invoke invoked_iff compare_iff)
variable {e : Element} {le : Bool} {table : Views} {env : Saved} {s : Buffer}
  {b t : Block} {q : Query} {i : Nat} {h : Memory} {edit : Mutation}
  {op : Action Query} {ops more : List (Action Query)}

structure Taken (table : Views) (e : Element) (le : Bool) (s : Buffer) (b : Block)
    (q : Query) (i : Nat) (h : Memory) : Prop where
  source : Trace (snapshot e le s b) () () ()
  length : Measured (q.input table s) e b IteratorSearch.start
  reads : ∀ u k, k < Objects.Arrays.maxLength → Probe (q.input table s) e le b u k
  trial : Trace (invoke (q.input table s) (format e).big [] q.want) IteratorSearch.start i h

theorem taken_iff : Taken table e le s b q i h ↔ IteratorSavedSlice.Taken table e le s b q i h := by
  constructor
  · intro done
    have image := snapshot_iff.mp done.source
    obtain ⟨copy,seen⟩ := (invoked_iff image).mp done.trial
    exact ⟨image,measured_iff.mp done.length,fun u k ok => probe_iff.mp (done.reads u k ok),
      copy,seen⟩
  · intro done
    exact ⟨snapshot_iff.mpr done.source,measured_iff.mpr done.measured,
      fun u k ok => probe_iff.mpr (done.reads u k ok),
      (invoked_iff done.source).mpr ⟨done.copy,done.expected⟩⟩

abbrev World := Saved × Buffer

def take (table : Views) (e : Element) (s : Buffer) (q : Query) :
    Code World IteratorSavedSlice.Snapshot :=
  isolate IteratorSearch.start (invoke (q.input table s) (format e).big [] q.want)

def check (table : Views) (e : Element) (q : Query) : Code World Unit :=
  .read fun p =>
  match q.use with
  | .current => (take table e p.2 q).bind fun _ => .done ()
  | .save =>
    match p.1 q.view with
    | none => (take table e p.2 q).bind fun result =>
        .write (install p.1 q.view result,p.2) (.done ())
    | some _ => .blocked "saved binding already occupied"
  | .lookup =>
    match p.1 q.view with
    | none => .blocked "missing saved binding"
    | some (id,heap) => (isolate heap (BorrowedSlice.compare id q.want)).bind fun _ => .done ()

theorem save (save : q.use = .save) (vacant : env q.view = none)
    (taken : Taken table e le s b q i h) :
    Runs machine (check table e q) (env,s) () (install env q.view (i,h),s) := by
  rw [check,Runs.read_iff,save]
  dsimp only
  rw [vacant]
  exact Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp taken.trial,rfl⟩,
    .write .done⟩

theorem current (fresh : q.use = .current) (taken : Taken table e le s b q i h) :
    Runs machine (check table e q) (env,s) () (env,s) := by
  rw [check,Runs.read_iff,fresh]
  exact Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp taken.trial,rfl⟩,.done⟩

theorem lookup (recheck : q.use = .lookup) (prior : env q.view = some (i,h)) :
    Runs machine (check table e q) (env,s) () (env,s) ↔ IteratorResizeSlice.Equal h i q.want := by
  rw [check,Runs.read_iff,recheck]
  dsimp only
  rw [prior]
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,ran,_⟩
    exact (compare_iff.mp (isolate_iff.mp ran).1).1
  · intro ok
    exact ⟨_,_,isolate_iff.mpr ⟨compare_iff.mpr ⟨ok,rfl⟩,rfl⟩,.done⟩

end JsProof.Test262.RetainedSlice
