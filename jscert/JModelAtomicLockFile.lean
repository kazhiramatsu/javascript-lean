import JModelAtomicLockScript
import JModelAsyncWaitChecks
import JModelPipeline

/-!
One trace must work for every agent interpretation permitted by the
selected stability profile. The assertion plan checks symbolic equality,
which is equivalent to agreement under every such interpretation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicLockFile
open Test262 Test262.AtomicLockFree AtomicLockScript
open Flow.Linear (Code machine insist)
variable {W Q R : Type} (sys : Flow.System W Q R) (s : W)
    {strict : Bool} {src : String} {p : AtomicLockFree.Program} {n : Nat}
    {profile : AtomicLockFree.Profile} {log : List Comparison} {state : AtomicLockFree.State}

def check (c : Comparison) : Code AtomicLockFree.State Unit :=
  insist c.equal (.done ())

theorem check_iff {c : Comparison} {t : AtomicLockFree.State} :
    Flow.Runs machine (check c) state () t ↔ (∀ a, c.holds a) ∧ state = t := by
  rw [check,AsyncWaitInput.guard_iff,Comparison.valid,Flow.Runs.done_iff]
  exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,rfl,b⟩⟩

def Evidence (p : AtomicLockFree.Program) (n : Nat) :=
  ∃ log state, n = log.length ∧
    Flow.Runs machine (scriptPlan p.profile.fixed8 p.code) {} log state ∧
    Flow.Runs machine (Flow.Series.compile check log) state () state

theorem evidence_iff : Evidence p n ↔ AtomicLockFree.Runs strict p n := by
  constructor
  · rintro ⟨l,t,count,exec,checks⟩
    have all := (AsyncWaitChecks.every (P := fun c => ∀ a, c.holds a)
      (fun _ _ => check_iff)).mp checks
    exact ⟨l,t,count,fun a => ⟨script_iff.mp exec,fun _ m => all.1 _ m a⟩⟩
  · rintro ⟨l,t,count,all⟩
    exact ⟨l,t,count,script_iff.mpr (all (fun _ => false)).reached,
      (AsyncWaitChecks.every (P := fun c => ∀ a, c.holds a) (fun _ _ => check_iff)).mpr
        ⟨fun _ m a => (all a).compared _ m,rfl⟩⟩

theorem file : AtomicLockFree.PassAs profile strict src ↔
    Accepted sys s AtomicLockFree.lex AtomicLockFree.parse strict src
      (fun p => p.profile = profile ∧ ∃ n, Evidence p n) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,b,k,h,r,m,done⟩ => ⟨ts,b,h,r,m,k,evidence_iff.mpr done⟩,
    fun ⟨ts,b,h,r,m,k,done⟩ => ⟨ts,b,k,h,r,m,evidence_iff.mp done⟩⟩

end JsProof.JSCert.Registered.AtomicLockFile
