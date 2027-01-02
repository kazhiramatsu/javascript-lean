import FlowSwitchScopeRun
import Test262SwitchScope

/-!
The original assertion coverage and eval log requirements are checked
on the final store. Its freshness is a consequence of opening each
lexical site exactly once, starting at the mode's initial address.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.SwitchScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Datum Text)
open SwitchScope (Store Site Env Addr)
variable {s t : Store} {site : Site} {src : Text} {name : String}
open SwitchScope (V Stmt)
variable {v : V} {r : TryFlow.Result V} {b : SwitchScope.Block}
open SwitchScope (Action Assertion Mode)
variable {a : Action} {as bs : List Action} {out : V} {p : SwitchScope.Program}

open SwitchScope (lex parse check)

def Observed (p : SwitchScope.Program) :=
  ∃ t, Trace (execute p) {outer := .undef} .undef t ∧ SwitchScope.complete p t = true

theorem observed_iff : Observed p ↔ SwitchScope.Observed p := by
  constructor
  · rintro ⟨t,ran,complete⟩
    have h := execute_iff.mp ran
    exact ⟨t,h,complete,h.valid p.mode.valid⟩
  · rintro ⟨t,ran,complete,_⟩
    exact ⟨t,execute_iff.mpr ran,complete⟩

theorem check_iff : check p = true ↔ Observed p :=
  SwitchScope.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ SwitchScope.Pass strict src := by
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
  SwitchScope.replay (pass_iff.mp ok)

end JsProof.Test262.SwitchScopeComposition
