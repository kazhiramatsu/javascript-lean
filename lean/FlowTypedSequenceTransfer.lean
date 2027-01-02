import FlowTypedSequenceBatch
import FlowTypedStorageCommit
import Test262TypedStaticValues

/-! Thread the backing byte history through an abstract run followed by
all scalar writes. A second call can start on that exact history. The
state folded by the VM includes each representation update. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSequencePlans
open Flow.Linear (Code machine expansion isolate isolate_iff)
open Flow.TypedSequence (Port Models tick drive bounded_iff exact_static)
open Flow (Runs)
open Flow.Events (compile)
open DataViewFlow (Trace)
open Objects.TypedArrays.Static (End Ops Context)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
variable {A B S : Type} {xs : List A} {op : A → Code Unit B} {expected : A → B}
open TypedStaticValues (State Memory)
open Objects.TypedArrays (Witness)
open Objects.DataViews (History)
open ByteConversions (Column)
open TypedColumnPlans (writes)
open Flow.TypedSequence (drive tick)
variable {w : Witness} {le : Bool} {ctx : Context} {ops : Ops State} {port : Port State}
  {z : End State} {ys : Column} {start stop : History} {h : Memory} {n fuel : Nat}

def transfer (port : Port State) (ctx : Context) (ops : Ops State) (h : Memory)
    (w : Witness) (le : Bool) (fuel : Nat) : Code History (Report State × Column) :=
  (isolate h (drive (tick port ctx ops) fuel .start)).bind fun result =>
    (writes w le 0 result.2.extra.raw).bind fun xs => .done (result,xs)

theorem transfer_iff :
    Trace (transfer port ctx ops h w le fuel) start (finish z,ys) stop ↔
      Trace (invoke port ctx ops h fuel) () (finish z) () ∧
      Trace (writes w le 0 z.heap.extra.raw) start ys stop := by
  rw [transfer,Trace,Flow.VM.execution_iff,Runs.bind_iff,invoke,finish,Trace,
    Flow.VM.execution_iff,isolate_iff,and_iff_left rfl,Trace,Flow.VM.execution_iff]
  constructor
  · rintro ⟨result,u,one,more⟩
    obtain ⟨values,t,two,last⟩ := Runs.bind_iff.mp more
    cases last
    obtain ⟨ran,rfl⟩ := isolate_iff.mp one
    exact ⟨ran,two⟩
  · rintro ⟨one,two⟩
    exact ⟨_,start,isolate_iff.mpr ⟨one,rfl⟩,Runs.bind_iff.mpr ⟨ys,stop,two,.done⟩⟩

def Transfer (port : Port State) (ctx : Context) (ops : Ops State) (h : Memory)
    (w : Witness) (le : Bool) (n : Nat) (z : End State) (ys : Column) (start stop : History) :=
  n ≤ 10 ∧ w.length = some n ∧ z.heap.extra.raw.length ≤ n ∧
    Eventually (fun fuel => Trace (transfer port ctx ops h w le fuel)
      start (finish z,ys) stop) ∧ TypedStaticStore.Valid stop

theorem transferred_iff (ok : Models port ops) :
    Transfer port ctx ops h w le n z ys start stop ↔
      Objects.TypedArrays.Static.Runs ctx ops h .start z ∧
      TypedStaticStore.Committed w le n z.heap.extra.raw ys start stop := by
  rw [Transfer,← TypedStorage.stored_iff,TypedStorage.Stored]
  constructor
  · rintro ⟨small,length,fits,⟨k,all⟩,valid⟩
    have first := (transfer_iff.mp (all k (Nat.le_refl _))).2
    exact ⟨(invoke_iff ok).mp ⟨k,fun n gt => (transfer_iff.mp (all n gt)).1⟩,
      small,length,fits,first,valid⟩
  · rintro ⟨exec,small,length,fits,written,valid⟩
    obtain ⟨k,all⟩ := (invoke_iff ok).mpr exec
    exact ⟨small,length,fits,⟨k,fun n gt => transfer_iff.mpr ⟨all n gt,written⟩⟩,valid⟩

end JsProof.Test262.TypedSequencePlans
