import JModelModuleStep
import Test262DynamicMeta

/-!
Run the two jobs with a caller-owned frame beside the promise table.
The recovery callback examines the constructor on the actual thrown
object. The completion callback consumes exactly one notification and
records its argument, including the rejection arm for arbitrary inputs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.MetaJobs
open Test262 Test262.DynamicMeta
open DynamicActive.Intrinsic (key)
open ModuleDynamic (returned)
open ModuleStep (changeState step)
open Flow (System Plan Runs)

variable {W Q R : Type} {sys : System (Pool × W) Q R} {x y : W}
  {store : ModuleMeta.State} {s t : Pool} {arg : Async.Value} {job : Pending} {r : Report}

def check (store : ModuleMeta.State) (id : Nat) (s : Pool) : Option Pool := do
  let (.normal (.object 11),_) ←
    DynamicActive.Intrinsic.read store.heap id (key "constructor") | none
  {s with queue := []}.settle 1 returned

def callback (store : ModuleMeta.State) : Plan (Pool × W) Q R Unit :=
  .read fun (s,_) => match s.queue with
    | [(.recover,.rejected (.object id))] => changeState (check store id)
    | _ => .blocked "expected a single rejection job"

theorem callback_iff : Runs sys (callback store) (s,x) () (t,y) ↔
    recover ⟨store,s⟩ = some t ∧ x = y := by
  have mismatch {u : Option Pool} {msg : String} (bad : u = none) :
      Runs sys (.blocked msg) (s,x) () (t,y) ↔ u = some t ∧ x = y := by
    rw [bad]
    exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  rw [callback,Runs.read_iff,recover]
  dsimp only
  rcases s.queue with _ | ⟨⟨tag,out⟩,tail⟩
  · exact mismatch rfl
  cases tag <;> cases out <;> try exact mismatch rfl
  rename_i v
  cases v <;> try exact mismatch rfl
  rename_i id
  cases tail with
  | nil => exact step (f := check store id)
  | cons => exact mismatch rfl

def notify : Plan (Pool × W) Q R Async.Value :=
  .read fun (s,_) => match s.queue with
    | [(.notify,reply)] =>
      (changeState (fun t => {t with queue := []}.settle 2 returned)).bind fun _ =>
        .done (match reply with | .fulfilled v | .rejected v => v)
    | _ => .blocked "expected a single notification job"

theorem notify_iff : Runs sys notify (s,x) arg (t,y) ↔
    announce s = some ⟨[[arg]],t⟩ ∧ x = y := by
  rw [notify,Runs.read_iff,announce]
  dsimp only
  rcases s.queue with _ | ⟨⟨tag,out⟩,tail⟩
  · exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  cases tag with
  | recover => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | notify =>
    cases tail with
    | cons => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
    | nil =>
      dsimp only
      rw [Runs.bind_iff]
      constructor
      · rintro ⟨_,⟨u,z⟩,ran,done⟩
        obtain ⟨settled,rfl⟩ := step.mp ran
        obtain ⟨eq,same⟩ := Runs.done_iff.mp done
        cases same
        cases eq
        rw [settled]
        exact ⟨rfl,rfl⟩
      · rintro ⟨h,rfl⟩
        obtain ⟨u,settled,h⟩ := Objects.Assign.bind_some_iff.mp h
        cases h
        exact ⟨(),(t,x),step.mpr ⟨settled,rfl⟩,Runs.done_iff.mpr ⟨rfl,rfl⟩⟩

def Processed (sys : System (Pool × W) Q R) (x : W) (job : Pending) (out : Report) :=
  ∃ u v, Runs sys (callback job.store) (job.tasks,x) () (u,x) ∧
    Runs sys notify (u,x) v (out.tasks,x) ∧ out.calls = [[v]]

theorem processed_iff : Processed sys x job r ↔ drive job = some r := by
  constructor
  · rintro ⟨u,v,recovery,report,calls⟩
    rw [drive,(callback_iff.mp recovery).1,Option.bind_eq_bind,Option.bind_some,
      (notify_iff.mp report).1,← calls]
  · intro h
    obtain ⟨u,recovery,announced⟩ := Objects.Assign.bind_some_iff.mp h
    have answer := announced
    unfold announce at announced
    rcases eq : u.queue with _ | ⟨⟨tag,out⟩,tail⟩ <;> rw [eq] at announced
    · contradiction
    cases tag with
    | recover => contradiction
    | notify =>
      cases tail with
      | cons => contradiction
      | nil =>
        dsimp only at announced
        obtain ⟨t,done,found⟩ := Objects.Assign.bind_some_iff.mp announced
        cases found
        exact ⟨u,_,callback_iff.mpr ⟨recovery,rfl⟩,notify_iff.mpr ⟨answer,rfl⟩,rfl⟩

end JsProof.JSCert.Registered.MetaJobs
