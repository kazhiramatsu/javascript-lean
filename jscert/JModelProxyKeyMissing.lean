import JModelProxyKeySetup

/-! A missing descriptor is a successful internal method result.
All such calls, including the last one, must perform the trap and
the target invariant check before control can advance. -/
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
variable {ks : List Key}

def miss (m : Trap) (k : Key) : Command Test262.ProxyKeyOrder.State :=
  expect ((methods m).own proxy k) Option.isNone

theorem missed : Runs machine (miss m k) h () t ↔
    (ops m).own h proxy k = some (.normal none,t) :=
  (ProxyCommit.equal (expected:=none) (test:=Option.isNone)
    (fun d => by cases d <;> constructor <;> intro e <;> cases e <;> rfl)).trans
      ((implemented m).own proxy k)

theorem misses : Walk (miss m) h ks t ↔ Misses m h ks t := by
  induction ks generalizing h with
  | nil =>
    rw [Walk,Flow.VM.execution_iff,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Misses.finish,fun done => by cases done;rfl⟩
  | cons k ks ih =>
    rw [Walk,Flow.VM.execution_iff,Flow.Series.cons]
    constructor
    · rintro ⟨u,one,left⟩
      exact .step (missed.mp one) (ih.mp (Flow.VM.execution_iff.mpr left))
    · intro done
      cases done with
      | step first rest =>
        exact ⟨_,missed.mpr first,Flow.VM.execution_iff.mp (ih.mpr rest)⟩

theorem each {left right : List Key} :
    Walk (miss m) h (left ++ k::right) t ↔
      ∃ a b, Walk (miss m) h left a ∧
        Stage ((methods m).own proxy k) a none b ∧ Walk (miss m) b right t := by
  rw [TransferVM.splice]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr (missed.trans (((implemented _).own _ _).symm.trans stage.symm)) Iff.rfl

theorem listed : Stage ((methods m).keys proxy) h ks t ↔
    (ops m).keys h proxy = some (.normal ks,t) :=
  stage.trans ((implemented _).keys _)

end JsProof.JSCert.Registered.ProxyKeySequence
