import JModelAsyncDelivery
import Test262GeneratorResource

/-!
Record the suspended iterator and both resumptions in the same VM.
The final observation reads the own done property on the iterator
result. Repeating next on the completed iterator never calls dispose.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorRelease
open Test262 Flow.Linear AsyncMachine GeneratorResource
open GeneratorMeta (key)
open Objects.Generator (Resumed)

def resume (v : Bool) : Code Sync Bool :=
  .read fun s => fetch (pull v s) fun pair =>
  match pair with
  | (.normal done,t) => .write t (.done done)
  | _ => .blocked "generator threw"

theorem resumed_iff {v done : Bool} {s t : Sync} :
    Ends (resume v) s done t ↔ Resumed (next v) s () (.object iterator) (.normal done,t) := by
  rw [relation,runs_iff,← Objects.Generator.resume_iff]
  change _ ↔ pull v s = _
  rw [resume,effect,Flow.Linear.lookup]
  cases pull v s with
  | none => constructor <;> intro h <;> cases h
  | some pair =>
    obtain ⟨x,u⟩ := pair
    cases x <;> constructor <;> intro h <;> cases h <;> rfl

def record : Code Sync Unit := AsyncMachine.modify fun s =>
  (snapshot s.fr).map fun f => {s with fr:=f}

def finish (done : Bool) : Code Sync Bool :=
  match (expect done).own (key "done") with
  | some (.data (.primitive (.flag seen)) _ _ _) => record.bind fun _ => .done seen
  | _ => .blocked "missing done flag"

def ordinary (v : Bool) : Code Sync Bool :=
  record.bind fun _ => (resume v).bind fun _ =>
    record.bind fun _ => (resume v).bind finish

def fresh (b : Bool) : Sync := ⟨.suspendedStart,initial .sync b⟩

theorem discharged (b v : Bool) :
    Ends (ordinary v) (fresh b) true (finishedSync b v) := by
  refine AsyncMachine.bind.mpr ⟨(),startSync b,modify_iff.mpr rfl,?_⟩
  refine AsyncMachine.bind.mpr ⟨false,pausedSync b,resumed_iff.mpr (yielded v b),?_⟩
  refine AsyncMachine.bind.mpr ⟨(),observedSync b,modify_iff.mpr rfl,?_⟩
  refine AsyncMachine.bind.mpr ⟨true,stoppedSync b v,resumed_iff.mpr (closed v b),?_⟩
  exact trace_iff.mpr rfl

theorem ordinary_iff {b v d : Bool} {t : Sync} :
    Ends (ordinary v) (fresh b) d t ↔ sync b v = some (d,t) := by
  rw [synchronous]
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := unique (discharged b v) h
    rfl
  · intro h
    cases h
    exact discharged b v

theorem never_repeat (b v u : Bool) :
    Ends (resume u) (finishedSync b v) true (finishedSync b v) ∧
    leave .sync u (finishedSync b v).fr = none :=
  ⟨resumed_iff.mpr (GeneratorResource.done _ u), rfl⟩

end JsProof.JSCert.Registered.GeneratorRelease
