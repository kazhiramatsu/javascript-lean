import JModelTemplateTailPath
import Test262TemplateTail

/-!
The activation budget includes the final base case. A successful
strict Script returns true to the driver's original continuation. Fuel
exhaustion blocks the plan and does not synthesize a JS exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateTailFile
open Test262 Test262.TemplateTail
open IsolatedRead
open AsyncMachine (Ends)
open GeneratorMeta (V flag)

def run (p : TemplateTail.Program) : Nat → TemplateTail.Context → Job TemplateTail.Stop
  | 0,_ => .blocked "activation budget exhausted"
  | n+1,c => (TemplateTailStack.step p c).bind fun
    | .next t => run p n t
    | .done z => .done z

theorem run_eq (p : TemplateTail.Program) (fuel : Nat) (c : TemplateTail.Context) :
    extract (run p fuel c) = TemplateTail.run p fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run,link,TemplateTailStack.step_eq,TemplateTail.run]
    refine ModuleLogic.transition rfl ?_
    intro out
    cases out with
    | done => rfl
    | next t => exact ih t

def driver (p : TemplateTail.Program) (n : Nat) (ks : TemplateTail.Stack) (fuel : Nat) :
    Job (V × TemplateTail.Stack) :=
  (demand (initializeHelper n)).bind fun g =>
  (demand (TemplateTail.entry p ks g)).bind fun begin =>
  (run p fuel begin).bind fun endState => demand (resume endState)

theorem driver_eq (p : TemplateTail.Program) (n : Nat) (ks : TemplateTail.Stack) (fuel : Nat) :
    extract (driver p n ks fuel) = TemplateTail.execute p n ks fuel := by
  rw [driver,demand_link,TemplateTail.execute]
  refine ModuleLogic.transition rfl ?_
  intro g
  rw [demand_link]
  refine ModuleLogic.transition rfl ?_
  intro start
  rw [link,run_eq]
  exact ModuleLogic.transition rfl fun _ => asked _

structure Evidence (p : TemplateTail.Program) (n : Nat) (ks : TemplateTail.Stack) : Prop where
  helper : Ends (demand (initializeHelper n)) () (helpers n) ()
  entry : Ends (demand (TemplateTail.entry p ks (helpers n))) () (TemplateTail.begin p ks n) ()
  path : TemplateTailPath.Path p (TemplateTail.begin p ks n) n (finalState p ks n)
  result : (finalState p ks n).result = .undef
  resumed : Ends (demand (resume (finalState p ks n))) () (flag true,ks) ()

variable {p : TemplateTail.Program} {ks : TemplateTail.Stack} {n : Nat}

theorem execution : Evidence p n ks ↔ Execution p n ks := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    rw [trace,asked] at a b e
    exact ⟨a,b,TemplateTailPath.reached.mp c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨by rw [trace,asked]; exact a,by rw [trace,asked]; exact b,
      TemplateTailPath.reached.mpr c,d,by rw [trace,asked]; exact e⟩

theorem exact_budget (ok : Evidence p n ks) (fuel : Nat) :
    extract (driver p n ks fuel) = if n < fuel then some (flag true,ks) else none := by
  rw [driver_eq,(execution.mp ok).budget]

theorem enough (safe : n ≤ limit) :
    Ends (driver p n ks (n+1)) () (flag true,ks) () ∧ extract (driver p n ks n) = none := by
  rw [trace,driver_eq,driver_eq]
  exact (arbitrary p ks safe).starting

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {aux src : String} :
    TemplateTail.Pass aux src ↔ Helper aux ∧
      Accepted sys s TemplateTail.lex TemplateTail.parse true src
        (fun p => ∀ ks, Evidence p count ks) := by
  rw [accepted_iff]
  exact ⟨fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,fun ks => execution.mpr (d ks)⟩,
    fun ⟨k,ts,p,h,r,d⟩ => ⟨k,ts,p,h,r,fun ks => execution.mp (d ks)⟩⟩

end JsProof.JSCert.Registered.TemplateTailFile
