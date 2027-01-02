import JModelProxyKeyHandler
import JModelProxyMutationSteps

/-! Ordinary initialization puts each property in program order
with the specified receiver and search budget. Optional sealing or
freezing then acts on that target before any proxy command. -/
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
open Flow.OrdinaryAccess (set set_iff)
variable {xs : List Entry}

def install (x : Entry) : Command Test262.ProxyKeyOrder.State :=
  expect (Flow.OrdinaryAccess.set (port .read).fire target x.1 (numeric x.2) (.object target) 2)
    (fun b => decide (b = true))

theorem install_iff {n} :
    Runs machine (install (k,n)) h () t ↔
      Objects.Set inert h target k (numeric n) (.object target) 2 (.normal true,t) :=
  ProxyCommit.bool.trans (((set_iff (callbacks .read).fire ..)).trans Objects.set_iff.symm)

theorem initialized : Walk install h xs t ↔ Initialized h xs t := by
  induction xs generalizing h with
  | nil =>
    rw [Walk,Flow.VM.execution_iff,Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Initialized.done,fun done => by cases done;rfl⟩
  | cons x tail ih =>
    obtain ⟨k,n⟩ := x
    rw [Walk,Flow.VM.execution_iff,Flow.Series.cons]
    constructor
    · rintro ⟨u,one,left⟩
      exact .write (install_iff.mp one) (ih.mp (Flow.VM.execution_iff.mpr left))
    · intro done
      cases done with
      | write first rest =>
        exact ⟨_,install_iff.mpr first,Flow.VM.execution_iff.mp (ih.mpr rest)⟩

def prior : Option Objects.Integrity.Level → Command Test262.ProxyKeyOrder.State
  | none => .done ()
  | some level =>
    expect (Flow.Integrity.run direct target (.set level)) (fun b => decide (b = true))

theorem prior_iff {level} :
    Runs machine (prior level) h () t ↔ Prepared h t level := by
  cases level with
  | none => exact Flow.Series.empty (step:=install)
  | some level => exact ProxyCommit.bool.trans (stage.symm.trans (executed plain))

theorem setup {level} :
    (∃ u, Walk install h xs u ∧ Runs machine (prior level) u () t) ↔
      (fill h xs >>= fun u => prepare u level) = some t := by
  rw [Option.bind_eq_bind,Objects.Assign.bind_some_iff]
  exact exists_congr fun _ => and_congr (initialized.trans fill_iff.symm)
    (prior_iff.trans prepare_iff.symm)

end JsProof.JSCert.Registered.ProxyKeySequence
