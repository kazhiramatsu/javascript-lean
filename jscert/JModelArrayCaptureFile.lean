import JModelArrayCaptureHistory
import JModelPipeline

/-! Replay the complete call and both sets of observations. The
projection to two arguments properties holds with the full strict or
sloppy methods and arbitrary function and iterator identities. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SpeciesCaptureVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesCaptures (Realm V Entry slots Operation)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
open Test262.SpeciesScripts (initial)
variable {p : SpeciesCaptures.Program} {plan : SpeciesCaptures.Plan}
  {h t u : Realm} {n fn self : Nat}

variable {W Q R : Type} {sys : Flow.System W Q R} {s : W} {src : String} {strict : Bool}

def main (p : SpeciesCaptures.Program) : Code (Nat × ObjectId) :=
  (call p).bind fun _ =>
  (observe p).bind fun n =>
  (receipt p n).bind fun self => .done (n,self)

def Execution (p : SpeciesCaptures.Program) (h : Realm) (n self : Nat) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (main p) initial)
    (Flow.VM.start (.done (n,self)) h)

theorem execution_iff : Execution p h n self ↔ SpeciesCaptures.Runs p h n self := by
  rw [Execution,Flow.VM.execution_iff,main,Runs.bind_iff]
  constructor
  · rintro ⟨_,u,called,rest⟩
    obtain ⟨count,a,checks,rest⟩ := Runs.bind_iff.mp rest
    obtain ⟨after,rfl⟩ := observed.mp checks
    obtain ⟨i,b,log,done⟩ := Runs.bind_iff.mp rest
    obtain ⟨saved,rfl⟩ := recorded.mp log
    cases done
    exact ⟨call_iff.mp called,after,saved⟩
  · intro ok
    exact ⟨(),h,call_iff.mpr ok.called,Runs.bind_iff.mpr ⟨n,h,observed.mpr ⟨ok.after,rfl⟩,
      Runs.bind_iff.mpr ⟨self,h,recorded.mpr ⟨ok.log,rfl⟩,.done⟩⟩⟩

theorem unique {m other} (first : Execution p h n self) (second : Execution p t m other) :
    (h,n,self) = (t,m,other) :=
  (execution_iff.mp first).unique (execution_iff.mp second)

theorem indexed (ran : Execution p h n self) :
    ∃ args o fn, SpeciesScripts.objectNamed h p.code.args = some args ∧ h.node args = some o ∧
    o.own Assign.lengthKey = some (Arguments.size 1) ∧
    o.own (Assign.indexKey 0) = some (.fresh (SpeciesScripts.index n)) ∧
    n ≤ Arrays.maxLength ∧ SpeciesScripts.objectNamed h p.fn = some fn ∧
    SpeciesCaptures.history h fn = [(.object self,[SpeciesScripts.index n])] ∧
    SpeciesCaptures.Saved p.code h self := by
  have witness := execution_iff.mp ran
  obtain ⟨args,o,id,live,cap,small⟩ := witness.after.arguments
  obtain ⟨fn,_,_,name,_,log,_,_,_,saved⟩ := witness.log
  exact ⟨args,o,fn,id,live,cap.1,cap.2,small,name,log,saved⟩

theorem signed_zero (ran : Execution p h n self)
    (zero : p.claims.first.eval = some (.number .posZero)) :
    n = 0 ∧ ∃ fn, SpeciesScripts.objectNamed h p.fn = some fn ∧
      SpeciesCaptures.history h fn = [(.object self,[.primitive (.number .posZero)])] :=
  (execution_iff.mp ran).positive_zero zero

def Checked (p : SpeciesCaptures.Program) :=
  SpeciesCaptures.valid p = true ∧ ∃ h n self, Execution p h n self

theorem checked_iff : Checked p ↔ SpeciesCaptures.check p = true := by
  rw [SpeciesCaptures.check_iff]
  exact ⟨fun ⟨valid,_,_,_,run⟩ => ⟨valid,_,_,_,execution_iff.mp run⟩,
    fun ⟨valid,_,_,_,run⟩ => ⟨valid,_,_,_,execution_iff.mpr run⟩⟩

theorem file : SpeciesCaptures.Pass strict src ↔
    ∃ a b, Accepted sys s (AccessorScan.lexCut a b) SpeciesCaptures.parse strict src Checked := by
  constructor
  · rintro ⟨a,b,ts,p,h,n,self,lex,parsed,valid,run,_,_⟩
    exact ⟨a,b,accepted_iff.mpr ⟨ts,p,lex,parsed,valid,h,n,self,execution_iff.mpr run⟩⟩
  · rintro ⟨a,b,file⟩
    obtain ⟨ts,p,lex,parsed,valid,h,n,self,run⟩ := accepted_iff.mp file
    exact ⟨a,b,ts,p,h,n,self,lex,parsed,valid,execution_iff.mp run,
      fun f iter => (SpeciesCaptures.both_modes n strict f iter).1,
      (SpeciesCaptures.both_modes n strict 0 0).2⟩

end JsProof.JSCert.Registered.SpeciesCaptureVM
