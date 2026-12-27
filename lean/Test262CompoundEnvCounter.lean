import Test262EnvRedirect
import Test262CompoundEnv

/-!
Keep the standard parser and execution rule. Attach an independently
checked, counterfactual first assertion failure to the same Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundEnvCounter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open CompoundEnv
open ObjectBox (World)

def project : CompoundEnv.Program → Option EnvRedirect.Plan
  | .recreate x => some ⟨x.plan.plan.context,x.plan.plan.scope,x.plan.plan.step,
      x.plan.plan.Ready,ready_iff,fun h => ObjectBox.read h x.plan.inner CompoundEnv.property,
      x.expectedInner⟩
  | .shadow x => some ⟨x.plan.context,x.plan.scope,x.plan.step,x.plan.Ready,ready_iff,
      readReturned,x.expectedInner⟩
  | _ => none

theorem saved {p : CompoundEnv.Program} {h : World} (ok : Passed p h)
    {q : EnvRedirect.Plan} (hit : project p = some q) : EnvRedirect.Saved q h := by
  cases ok with
  | recreate run =>
    cases hit
    obtain ⟨v,t,prepared,_,_,put,compare⟩ := run
    obtain ⟨_,inside,_,read,same,_⟩ := compare_same compare
    exact ⟨_,v,t,inside,prepared,put,read,same⟩
  | deleted _ => cases hit
  | shadow run =>
    cases hit
    obtain ⟨v,t,inside,_,prepared,put,read,same,_⟩ := run
    exact ⟨_,v,t,inside,prepared,put,read,same⟩

def check (ts : Tokens) (p : CompoundEnv.Program) (actual : V) (message : String) : Bool :=
  EnvRedirect.check ts (project p) actual message

def Counterfactual (effective : String) (actual : V) (message : String) : Prop :=
  ∃ ts p h, LexedWith CompoundEnv.lexAll false effective ts ∧ CompoundEnv.parse ts = some p ∧
    Passed p h ∧ EnvRedirect.Contrast ts (project p) h actual message

theorem alternative {src header body : String} {ts : Tokens} {p : CompoundEnv.Program}
    {actual : V} {message : String}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : CompoundEnv.lexAll body = .ok ts) (read : CompoundEnv.parse ts = some p)
    (evaluated : p.check = true) (checked : check ts p actual message = true) :
    Counterfactual (script false src) actual message := by
  obtain ⟨h,normal⟩ := check_iff.mp evaluated
  exact ⟨ts,p,h,lexedWith CompoundEnv.lexAll bind comment lex false,read,
    normal,EnvRedirect.contrast (saved normal) checked⟩

theorem Counterfactual.standard {effective message : String} {actual : V}
    (counter : Counterfactual effective actual message) : CompoundEnv.Pass false effective := by
  obtain ⟨ts,p,h,lex,read,normal,_⟩ := counter
  exact ⟨rfl,ts,p,h,lex,read,normal⟩
end JsProof.Test262.CompoundEnvCounter
