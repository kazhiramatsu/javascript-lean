import FlowClassIntegrityRun
import FlowErrorFamilyInvoke
import Test262ErrorIntegrity

/-!
Use ordinary integrity methods on the full receiver. No assumptions are
made about auxiliary slots or the values of accessors. A successful
second operation observes the state published by the first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ErrorIntegrityComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open ErrorFamily (World errorObject)
open Objects (Heap ObjectId)
open Objects.Integrity (Level ordinary Task)
open ErrorIntegrity (initial)
variable {S : Type} {h t : Heap S} {i : ObjectId} {b : Bool} {level : Level}
  {p : ErrorIntegrity.Program}

def operate {S : Type} (obj : ObjectId) (task : Task) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  Flow.Integrity.operate (Flow.Integrity.methods ordinary) (.object obj) task

theorem operate_iff {task : Task} {status : Objects.Completion Objects.Value} :
    Trace (operate i task) h status t ↔
    Objects.Integrity.apply ordinary h (.object i) task = some (status,t) :=
  Flow.VM.execution_iff.trans
    (Flow.Integrity.operate_iff (Flow.Integrity.models machine ordinary) ..)

def Checked (w : Heap S) (obj : ObjectId) (lvl : Level) (answer : Bool) :=
  ∃ after, Trace (operate obj (.set lvl)) w (.normal (.object obj)) after ∧
    Trace (operate obj (.check lvl)) after (.normal (.primitive (.flag answer))) after

theorem checked_iff : Checked h i level b ↔ ErrorIntegrity.SetAndChecked h i level b :=
  exists_congr fun _ => and_congr operate_iff operate_iff

theorem any_slots {o : Objects.Object} (present : h.node i = some o) (keys : o.Unique) :
    Checked h i level true :=
  checked_iff.mpr (ErrorIntegrity.any_slots present keys _)

def inspect {S : Type} (obj : ObjectId) (lvl : Level) : Code (Heap S) Bool :=
  (operate obj (.set lvl)).bind fun
    | .normal (.object j) => require (j = obj) <|
      (operate obj (.check lvl)).bind fun
        | .normal (.primitive (.flag observed)) => .done observed
        | _ => .blocked "expected normal integrity check"
    | _ => .blocked "expected integrity operation to return its receiver"

theorem inspected (ok : Checked h i level b) :
    ∃ after, Trace (inspect i level) h b after ∧
      Trace (operate i (.set level)) h (.normal (.object i)) after ∧
      Trace (operate i (.check level)) after (.normal (.primitive (.flag b))) after := by
  obtain ⟨u,set,test⟩ := ok
  refine ⟨u,bind_iff.mpr ⟨_,_,set,?_⟩,set,test⟩
  dsimp only
  rw [require,ite_eq_left rfl]
  exact bind_iff.mpr ⟨_,_,test,done_iff.mpr ⟨rfl,rfl⟩⟩

theorem inspect_iff {o : Objects.Object} (present : h.node i = some o) (keys : o.Unique) :
    Trace (inspect i level) h b t ↔
      Trace (operate i (.set level)) h (.normal (.object i)) t ∧
      Trace (operate i (.check level)) t (.normal (.primitive (.flag b))) t := by
  constructor
  · intro ok
    obtain ⟨_,actual,set,test⟩ := inspected (any_slots (level := level) present keys)
    obtain ⟨rfl,rfl⟩ := unique actual ok
    exact ⟨set,test⟩
  · rintro ⟨set,test⟩
    refine bind_iff.mpr ⟨_,_,set,?_⟩
    dsimp only
    rw [require,ite_eq_left rfl]
    exact bind_iff.mpr ⟨_,_,test,done_iff.mpr ⟨rfl,rfl⟩⟩

def run (q : ErrorIntegrity.Program) : Code World Bool :=
  (ErrorFamilyComposition.invoke q.family.name true q.message).bind fun
    | .object j => ErrorFamilyComposition.heap.lift id (inspect j q.level)
    | _ => .blocked "Error construction returned a primitive"

theorem checked_run {s : World}
    (made : initial.invoke p.family.name true p.message = some (.object i,s))
    (ok : Checked s.heap i p.level b) :
    ∃ final, Trace (run p) initial b final := by
  obtain ⟨u,hit,_⟩ := inspected ok
  refine ⟨{s with heap := u},bind_iff.mpr
    ⟨_,_,ErrorFamilyComposition.invoke_iff.mpr made,?_⟩⟩
  exact (lift_trace ErrorFamilyComposition.heap).mpr ⟨hit,rfl⟩

theorem canonical (q : ErrorIntegrity.Program) :
    ∃ final, Trace (run q) initial true final := by
  have made := ErrorIntegrity.constructed q.family q.message
  have facts := ErrorFamily.built initial q.family.proto q.message
  cases eq : initial.build q.family.proto q.message with
  | mk value s =>
    rw [eq] at facts made
    obtain ⟨j,rfl,_,seen,_⟩ := facts
    exact checked_run made (any_slots seen (ErrorIntegrity.unique_keys ..))

end JsProof.Test262.ErrorIntegrityComposition
