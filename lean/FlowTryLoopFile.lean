import FlowTryLoopRun
import Test262TryLoop

/-!
A Script must reach a protected statement and terminate normally.
No earlier failure can be hidden by a catch or finalizer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryLoopComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open TryFlowComposition (Block Implements)
open TryLoop (Loop Next carry discharge)
open TryLoop (Store Scope Slot Simple Stmt Comparison)
variable {s t : Store} {scope : Scope} {v : Atom} {r : TryFlow.Result Atom}
  {key : Slot} {op : TryLoop.Op} {z : Int} {p : Stmt}

open TryLoop (lex parse check)

def Observed (p : Stmt) : Prop :=
  ∃ x t, Trace (build p []) {} (.normal x) t ∧ 0 < t.tries ∧ t.failed = 0

theorem observed_iff : Observed p ↔ TryLoop.Observed p := by
  constructor
  · rintro ⟨x,t,run,tested,clean⟩
    exact ⟨_,x,t,TryLoop.implements p,build_iff.mp run,tested,clean,TryLoop.monitored p⟩
  · rintro ⟨f,x,t,impl,run,tested,clean,_⟩
    rw [← impl.unique] at run
    exact ⟨x,t,build_iff.mpr run,tested,clean⟩

theorem check_iff : check p = true ↔ Observed p := TryLoop.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryLoop.Pass strict src := by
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
  TryLoop.replay (pass_iff.mp ok)

end JsProof.Test262.TryLoopComposition
