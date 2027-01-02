import JModelKeyOperandInspect
import JModelPipeline

/-!
A single execution covers setup, evaluation of all arguments, key
coercion, access, and the assertions. Prove that the returned answer
and the exact final heap are independent of the proof witnesses.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.KeyArgument
open Test262 Test262.KeyOperand
open Objects (ObjectId Heap Key)
open Flow.Linear (Code machine insist insisting fetch fetching)
open AsyncMachine (Ends)
variable {h t u : KeyOperand.World} {xs ys : List KeyOperand.Setup}
  {i j : ObjectId} {k : Key} {x : KeyOperand.V} {c : KeyOperand.Call}
  {req : KeyOperand.Request} {ans : KeyOperand.Answer}
  {p : KeyOperand.Program} {strict : Bool} {src : String}

def scriptPlan (p : KeyOperand.Program) : Code KeyOperand.World KeyOperand.Answer :=
  (Flow.Series.compile step p.setup).bind fun _ =>
    (arguments p.request).bind fun c =>
      (execute c).bind fun ans =>
        insist (agrees p.typeError ans) <|
        (Flow.Series.compile (guardTest ans) p.assertions).bind fun _ => .done ans

theorem replay :
    Ends (scriptPlan p) initial ans t ↔
    ∃ h c, build initial p.setup = some h ∧ prepare h p.request = some c ∧
    Executes c (ans,t) ∧ OutcomeOK p.typeError ans ∧
      ∀ a ∈ p.assertions, Holds t ans a := by
  rw [scriptPlan,AsyncMachine.bind]
  constructor
  · rintro ⟨⟨⟩,h,setup,steps⟩
    obtain ⟨c,heap,args,body⟩ := AsyncMachine.bind.mp steps
    obtain ⟨evaluated,rfl⟩ := prepared.mp args
    obtain ⟨r,u,call,rest⟩ := AsyncMachine.bind.mp body
    obtain ⟨agreed,obs⟩ := AsyncMachine.checked.mp rest
    obtain ⟨⟨⟩,s,tests,done⟩ := AsyncMachine.bind.mp obs
    obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp (AsyncMachine.relation.mp done)
    obtain ⟨seen,rfl⟩ := inspected.mp (AsyncMachine.relation.mp tests)
    exact ⟨h,c,configured.mp setup,evaluated,executes.mp call,answer.mp agreed,seen⟩
  · rintro ⟨h,c,setup,args,call,agreed,seen⟩
    exact ⟨(),h,configured.mpr setup,AsyncMachine.bind.mpr
      ⟨c,c.heap,prepared.mpr ⟨args,rfl⟩,AsyncMachine.bind.mpr
        ⟨ans,t,executes.mpr call,AsyncMachine.checked.mpr ⟨answer.mpr agreed,
          AsyncMachine.bind.mpr ⟨(),t,AsyncMachine.relation.mpr (inspected.mpr ⟨seen,rfl⟩),
            AsyncMachine.relation.mpr .done⟩⟩⟩⟩⟩

def Evidence (p : KeyOperand.Program) := ∃ r t, Ends (scriptPlan p) initial r t

theorem evidence : Evidence p ↔ KeyOperand.Verified p := by
  constructor
  · rintro ⟨r,t,ran⟩
    obtain ⟨h,c,ok⟩ := replay.mp ran
    exact ⟨h,c,r,t,ok⟩
  · rintro ⟨h,c,r,t,ok⟩
    exact ⟨r,t,replay.mpr ⟨h,c,ok⟩⟩

theorem unique {other : KeyOperand.Answer}
    (a : Ends (scriptPlan p) initial ans t) (b : Ends (scriptPlan p) initial other u) :
    ans = other ∧ t = u := AsyncMachine.unique a b

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) :
    KeyOperand.Pass strict src ↔
    Accepted sys s KeyOperand.lexAll KeyOperand.parse strict src Evidence := by
  rw [accepted_iff,KeyOperand.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl evidence.symm)

end JsProof.JSCert.Registered.KeyArgument
