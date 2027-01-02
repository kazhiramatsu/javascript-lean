import JModelProxyKeyFile

/-! Recover the same final heap from the public relational judgment,
including false test results and the empty definition case. -/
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
open Test262.GeneratorMeta (repack)

theorem collect_exact {c : Collection} :
    Collected m h c t ↔ gather m h c = some t := by
  rw [← collected]
  refine ⟨?_,gathered⟩
  intro proof
  cases proof with
  | define site keys steps _ =>
    rw [gather,site]
    exact repack keys (absent_iff.mpr steps)
  | describe keys site steps =>
    rw [gather]
    refine repack keys ?_
    dsimp only
    rw [site]
    exact absent_iff.mpr steps

theorem action_exact {a : Action} : Finished m h t a ↔ perform m h a = some t := by
  cases a with
  | gather => exact collect_exact
  | integrity task =>
    refine ⟨?_,fun run => finished.mp (performed run)⟩
    rintro ⟨b,v,path,_,result⟩
    have ran := (Flow.Integrity.run_iff (implemented m) proxy task).mp
      (stage.mp (started.mpr path))
    rw [perform]
    refine repack ran ?_
    cases task with
    | set level =>
      cases b
      · cases result.1
      · rfl
    | check => rfl

theorem active_exact {s : Script} : Active s t ↔ Test262.ProxyKeyOrder.run s = some t := by
  refine ⟨?_,fun ran => active.mp (Test262.ProxyKeyOrder.executed ran)⟩
  rintro ⟨a,b,entries,begin,done⟩
  exact repack (fill_iff.mpr (initialized.mp entries))
    (repack (prepare_iff.mpr (prior_iff.mp begin)) (action_exact.mp done))

theorem unique {s : Script} (x : Active s t) (y : Active s u) : t = u :=
  Option.some.inj ((active_exact.mp x).symm.trans (active_exact.mp y))

theorem accepts {p : Test262.ProxyKeyOrder.Program} : Checked p ↔ check p = true := by
  refine ⟨?_,fun done => (checked p).mp (verified done)⟩
  rintro ⟨t,ran,seen⟩
  exact (observed (active_exact.mp ran)).mpr (comparison.mpr (reports.mp seen))

end JsProof.JSCert.Registered.ProxyKeySequence
