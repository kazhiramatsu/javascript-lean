import FlowTryScopeRun
import FlowParameterScopeInspect
import Test262TryScope

/-!
Check all observations in source order against the final state. The
block's lexical frame can be reached only through a captured closure.
At least one saved closure must be called for this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Region Chain globals parameters variables)
open ParameterScopeComposition (put put_eq assign assign_eq save save_eq)
open Values (Datum Text)
open TryScope (Effect)
variable {s t : Store} {env : Chain} {a : Effect} {as bs : List Effect}
open TryScope (Pattern Payload asArray)
variable {pat : Pattern} {payload : Payload} {src : Text}
variable {p : TryScope.Program}

open TryScope (lex parse check Probe Origin)
open ParameterScopeComposition (verify verify_iff)

def asCheck (q : Probe) : ParameterScope.Check :=
  match q.key with
  | .outer => ⟨"x",false,q.expected⟩
  | .call probe => ⟨probe,true,q.expected⟩

theorem asCheck_iff (q : Probe) (s : Store) :
    (asCheck q).accepts s = true ↔ Origin.Read s q.key q.expected := by
  rw [←TryScope.probe_iff,Probe.check,ParameterScope.Check.accepts]
  have same : (asCheck q).actual s = q.key.read s := by
    obtain ⟨key,_⟩ := q
    cases key with
    | outer =>
      rw [ParameterScope.Check.actual]
      dsimp only [asCheck,Origin.read]
      cases s.read "x" globals with
      | none => rfl
      | some cell => cases cell <;> rfl
    | call probe =>
      rw [ParameterScope.Check.actual]
      dsimp only [asCheck,Origin.read]
      cases s.read probe globals with
      | none => rfl
      | some cell => cases cell <;> rfl
  have expected : (asCheck q).expected = q.expected := by
    rw [asCheck]; cases q.key <;> rfl
  rw [same,expected]
  cases q.key.read s <;> exact Iff.rfl

theorem inspected (qs : List Probe) (s : Store) :
    Trace (verify (qs.map asCheck)) s () s ↔
      ∀ q ∈ qs, Origin.Read s q.key q.expected := by
  rw [verify_iff,and_iff_left rfl,←TryScope.verify_iff]
  induction qs with
  | nil => exact Iff.rfl
  | cons q qs ih =>
    rw [List.map_cons,List.all_cons,TryScope.verify,Bool.and_eq_true,Bool.and_eq_true,
      asCheck_iff,TryScope.probe_iff,ih]

def Observed (p : TryScope.Program) : Prop :=
  ∃ t, Trace (run p) {} () t ∧ TryScope.usesClosure (p.first :: p.rest) = true ∧
    Trace (verify ((p.first :: p.rest).map asCheck)) t () t

theorem observed_iff : Observed p ↔ TryScope.Observed p :=
  exists_congr fun _ => and_congr run_iff (and_congr Iff.rfl (inspected ..))

theorem check_iff : check p = true ↔ Observed p :=
  TryScope.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryScope.Pass strict src := by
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
  TryScope.replay (pass_iff.mp ok)

end JsProof.Test262.TryScopeComposition
