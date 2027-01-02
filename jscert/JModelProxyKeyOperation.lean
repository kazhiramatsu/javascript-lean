import JModelProxyKeyVisit
import JModelProxyKeyCollect

/-! The result exposed by Object.seal/freeze differs from the
Boolean returned by the corresponding test. The VM performs both
the internal walk and the exact surface conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyKeySequence
open Objects (Heap ObjectId Object Descriptor Key Outcome)
open Objects.Properties (Fields)
open Objects.Integrity (ordinary Task)
open Flow.Effect (Implements)
open Flow.Linear (machine effect runs_iff sequence)
open Flow.ObjectEffect (next chain)
open ProxyTransfer (Code Feeds)
open ProxyCommit (Stage stage)
variable {S A : Type}
open Test262.ProxyKeyOrder
open Test262.IntegrityHandler (target proxy trap handler receives)
variable {m : Trap} {i j f : ObjectId} {h t u : World} {k : Key} {fields : Fields}
open TransferVM (Walk)
open ProxyCommit (Command expect)
open Flow (Runs)
open Flow.Integrity (operate operate_iff)
variable {task : Task} {b : Bool} {v : Objects.Value}

def Answer (task : Task) (b : Bool) (v : Objects.Value) : Prop :=
  match task with
  | .set _ => b = true ∧ v = Objects.Value.object proxy
  | .check _ => v = Objects.Value.primitive (.flag b)

theorem answer (yes : Objects.Integrity.Runs (ops m) h proxy task (.normal b,t))
    (out : Objects.Integrity.apply (ops m) h (.object proxy) task = some (.normal v,t)) :
    Answer task b v := by
  dsimp only [Objects.Integrity.apply,Objects.Integrity.after] at out
  rw [Objects.Integrity.run_iff.mpr yes] at out
  cases task with
  | set level =>
    cases b
    · cases out
    · cases out;exact ⟨rfl,rfl⟩
  | check level => cases out;rfl

def Finished (m : Trap) (h t : World) : Action → Prop
  | .gather c => Collected m h c t
  | .integrity task => ∃ b v, Started (methods m) proxy task h b t ∧
    Stage (operate (methods m) (.object proxy) task) h v t ∧ Answer task b v

theorem finished {a : Action} : Performed m h t a ↔ Finished m h t a := by
  cases a with
  | gather c => exact collected
  | integrity task =>
    constructor
    · rintro ⟨b,v,yes,out⟩
      exact ⟨b,v,started.mp ((executed (implemented m)).mpr yes),
        stage.mpr ((operate_iff (implemented m) _ _).mpr out),answer yes out⟩
    · rintro ⟨b,v,path,done,_⟩
      exact ⟨b,v,(executed (implemented m)).mp (started.mpr path),
        (operate_iff (implemented m) _ _).mp (stage.mp done)⟩

def Active (s : Script) (t : World) :=
  ∃ a b, Walk install (initial s.trap) s.entries a ∧ Runs machine (prior s.before) a () b ∧
    Finished s.trap b t s.action

theorem active {s : Script} : Executed s t ↔ Active s t := by
  unfold Executed Active
  exact exists_congr fun _ => exists_congr fun _ => and_congr initialized.symm
    (and_congr prior_iff.symm finished)

end JsProof.JSCert.Registered.ProxyKeySequence
