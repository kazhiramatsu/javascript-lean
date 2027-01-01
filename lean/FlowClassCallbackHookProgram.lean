import FlowClassCallbackHookLift
import FlowLinearIsolate

/-! The same event trail and final heap are observed at every budget.
    Discarding the extra log after monitoring leaves the caller's result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.Callback.Replacement
open Objects.ArrayCallback (Ops Event)
open Profile (Store Input Call)
variable {S A : Type} {ops : Ops S}
variable {m : Methods S}

def hooks (m : Methods S) (ops : Ops S) : Direct S where
  box v := operation (IndexSearch.boxed m.base v)
  get i k := operation (m.base.get i k)
  has i k := operation (m.base.has i k)
  convert v := operation (m.base.convert v)
  callable v := .read fun s => .done (ops.callable s.heap v)
  allocate i n := operation (m.allocate i n)
  invoke c := operation (m.invoke c)
  create i k v := operation (m.create i k v)
  observe := note

theorem replace (ok : Models m ops) :
    Hooks system (Profile.machine ops) (hooks m ops) (Profile.hooks ops) where
  box v := operation_exact (IndexSearch.boxed_iff ok.base v) fun _ =>
    Profile.Flat.operation (fun h => Objects.ArraySearch.toObject ops.base h v)
  get i k := operation_exact (ok.base.get i k) fun _ =>
    Profile.Flat.operation (fun h => ops.base.get h i k)
  has i k := operation_exact (ok.base.has i k) fun _ =>
    Profile.Flat.operation (fun h => ops.base.has h i k)
  convert v := operation_exact (ok.base.convert v) fun _ =>
    Profile.Flat.operation (fun h => ops.base.convert h v)
  callable _ := by apply Same.read; intro _; exact Same.done _
  invoke c := operation_exact (ok.invoke c) fun _ => Profile.Flat.invoke c
  allocate i n := operation_exact (ok.allocate i n) fun _ =>
    Profile.Flat.operation (fun h => ops.allocate h i n)
  create i k v := operation_exact (ok.create i k v) fun _ =>
    Profile.Flat.operation (fun h => ops.create h i k v)
  observe := note_exact

def program (m : Methods S) (ops : Ops S) (r : Input) (limit : Nat) :
    Linear.Code (Profile.State S) (Objects.Completion Val) :=
  RequestFree.embed (monitor (hooks m ops) r limit)

theorem monitored (ok : Models m ops) {h log out state r limit} :
    VM.Trace Linear.expansion (VM.start (program m ops r limit) ⟨h,log⟩)
      (VM.start (.done out) state) ↔
      ∃ tr, Objects.ArrayCallback.run ops h r limit = some tr ∧
        tr.result = out ∧ state = ⟨tr.heap,tr.events.reverse ++ log⟩ := by
  rw [VM.execution_iff,program,RequestFree.runs_iff (src := system),
    (replace ok).monitor,Profile.bounded_iff]

def invoke (m : Methods S) (ops : Ops S) (r : Input) (limit : Nat) :
    ObjectEffect.Code S Empty Empty Val :=
  .read fun h => (Linear.isolate ⟨h,[]⟩ (program m ops r limit)).bind fun result =>
    .write result.2.heap (.done result.1)

theorem invoke_iff (ok : Models m ops) (r limit) :
    Effect.Implements Linear.machine (invoke m ops r limit)
      (fun h => Objects.ArrayCallback.invoke ops h r limit) := by
  intro h a t
  rw [invoke,Runs.read_iff,Runs.bind_iff]
  dsimp only [Objects.ArrayCallback.invoke]
  constructor
  · rintro ⟨⟨out,post⟩,u,first,last⟩
    obtain ⟨ran,_⟩ := Linear.isolate_iff.mp first
    obtain ⟨tr,run,rfl,rfl⟩ := (monitored ok).mp (VM.execution_iff.mpr ran)
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp (Runs.write_iff.mp last)
    rw [run]
    rfl
  · intro someOutput
    obtain ⟨tr,run,eq⟩ := Objects.Assign.map_some someOutput
    cases eq
    exact ⟨(tr.result,⟨tr.heap,tr.events.reverse ++ []⟩),h,
      Linear.isolate_iff.mpr ⟨VM.execution_iff.mp ((monitored ok).mpr ⟨tr,run,rfl,rfl⟩),rfl⟩,
      .write .done⟩

end JsProof.Flow.Callback.Replacement
