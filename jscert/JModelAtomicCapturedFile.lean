import JModelAtomicCapturedRoute
import JModelPipeline

/-!
Fix detach versus growth according to the registration. For each
successful input the hook runs once, independently of later actions.
Growth gives a counterfactual check using the post-hook length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicCapturedFile
open Test262 Test262.AtomicCaptured AtomicCapturedRoute
open AsyncMachine (Ends)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict detach : Bool} {src : String} {p : AtomicCaptured.Program} {n : Nat}

def Evidence (p : AtomicCaptured.Program) (n : Nat) :=
  p.form.compatible p.change = true ∧ p.change.Realized ∧
  (∀ prior k, Ends (invoke p.form p.change k) (p.change.begin prior)
    p.form.result (p.change.endState prior)) ∧
  byteLength p.change.last = p.expectedBytes ∧ n = 2

theorem evidence_iff : Evidence p n ↔ AtomicCaptured.Runs strict p n := by
  constructor
  · rintro ⟨form,setup,all,bytes,count⟩
    exact ⟨form,setup,fun prior resume => invoke_iff.mp (all prior (later resume)),bytes,count⟩
  · intro ok
    exact ⟨ok.form,ok.setup,skipped ok.form,ok.after,ok.count⟩

theorem post (ok : Evidence p n) {prior k answer state}
    (ran : Ends (invoke p.form p.change k) (p.change.begin prior) answer state) :
    answer = p.form.result ∧ state = p.change.endState prior ∧
      byteLength state.capacity = p.expectedBytes ∧ state.hooks = prior + 1 := by
  obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (ok.2.2.1 prior k) ran
  exact ⟨rfl,rfl,ok.2.2.2.1,rfl⟩

theorem growth (ok : Evidence p n) (changed : p.change.growing = true) (prior : Nat) :
    Ends (AtomicGate.check p.form.op (Form.target p.change) p.change.convert)
      (p.change.begin prior) (.error .rangeError) (p.change.endState prior) ∧
    Ends (AtomicGate.check p.form.op ⟨some p.change.after,p.change.shared⟩
      (fun now => (.ok 0,now))) (p.change.endState prior)
        (.ok ((AtomicAccess.Checked.mk p.change.after 1).loc 0)) (p.change.endState prior) := by
  obtain ⟨previous,current⟩ := grew ok.1 changed prior
  exact ⟨AtomicGate.check_iff.mpr previous,AtomicGate.check_iff.mpr current⟩

theorem file : AtomicCaptured.PassAs detach strict src ↔
    Accepted sys s AtomicCaptured.lex AtomicCaptured.parse strict src
      (fun p => p.change.detached = detach ∧ ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,m,done⟩ => ⟨ts,b,h,r,m,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,m,k,done⟩ => ⟨ts,b,k,h,r,m,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicCapturedFile
