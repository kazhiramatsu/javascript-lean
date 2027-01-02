import FlowTrySwitchCall
import Test262TrySwitch

/-!
The wrapped form enters an outer try before invoking the switch.
Each instruction shares the same counters. Passing requires a real
finalizer visit and no failed guard at the end of the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TrySwitchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryLoop (Store Stmt Scope)
open TryLoopComposition (Statement Atom Represents follow follow_eq build builds put)
open TrySwitch (Clause result rescue)
variable {s t : Store} {n : Int} {f : TrySwitch.Function} {out : Except Atom Atom}
open TrySwitch (Instruction outer)
variable {p q : TrySwitch.Program} {i : Instruction}

open TrySwitch (lex parse check)

def normal : TryFlow.Result Atom → Code Store Unit
  | .normal _ => .done ()
  | _ => .blocked "abrupt instruction"

def step : Instruction → Code Store Unit
  | .plain p => (build p []).bind normal
  | .expect f v n => (invoke f v).bind fun
    | .ok a => insist (decide (a = .integer n)) (.done ())
    | .error _ => .blocked "unhandled exception"
  | .wrapped f v n => .read fun s =>
    .write (TryFunction.enter s) <|
      (invoke f v).bind fun a =>
        (TryFunctionComposition.observe 3 a (outer n) []).bind normal

theorem step_eq (i : Instruction) (s : Store) : store (step i) s = i.step s := by
  cases i with
  | plain p =>
    rw [step,store_bind,builds p [] s,Instruction.step]
    apply continue_eq; rintro ⟨r,t⟩
    cases r <;> rfl
  | expect f v n =>
    rw [step,store_bind,invoke_eq,Instruction.step]
    apply continue_eq; rintro ⟨answer,t⟩
    cases answer with
    | error => rfl
    | ok a =>
      dsimp only
      rw [store_test]; rfl
  | wrapped f v n =>
    rw [step,store_read,store_write,store_bind,invoke_eq,Instruction.step]
    apply continue_eq; rintro ⟨answer,t⟩
    rw [store_bind,TryFunctionComposition.observe_eq _ _ _ [] t]
    apply continue_eq; rintro ⟨r,u⟩; cases r <;> rfl

theorem step_iff : Trace (step i) s () t ↔ TrySwitch.Step i s t := by
  rw [Trace,store_trace,step_eq,TrySwitch.step_iff]

def run := Flow.Series.compile step

theorem run_eq (p : TrySwitch.Program) (s : Store) : store (run p) s = TrySwitch.run p s := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih =>
    rw [run,Flow.Series.compile,TrySwitch.run]
    exact store_after (step_eq ..) ih

theorem run_iff : Trace (run p) s () t ↔ TrySwitch.Trace p s t := by
  rw [Trace,store_trace,run_eq,TrySwitch.run_iff]

theorem append : Trace (run (p ++ q)) s () t ↔
    ∃ u, Trace (run p) s () u ∧ Trace (run q) u () t :=
  Flow.Series.trace_append

def Observed (p : TrySwitch.Program) : Prop :=
  ∃ u, Trace (run p) {} () u ∧ 0 < u.finalized ∧ u.failed = 0

theorem observed_iff : Observed p ↔ TrySwitch.Observed p :=
  exists_congr fun _ => and_congr run_iff Iff.rfl

theorem check_iff : check p = true ↔ Observed p :=
  TrySwitch.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TrySwitch.Pass strict src := by
  constructor
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨ts,p,input,parsed,run⟩; exact ⟨ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  TrySwitch.replay (pass_iff.mp ok)

end JsProof.Test262.TrySwitchComposition
