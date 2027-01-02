import FlowEvalOtherRealmRun

/-!
Both compiler paths resolve the callee via the caller's otherEval
binding. An admitted source recovers a fresh foreign data property,
the saved caller store and an unchanged foreign local frame.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalOtherRealmComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root)
open EvalCellsComposition (readValue readValue_iff readValue_eq absent absent_eq
  publish publish_eq declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh initial entry programBody)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code : Text}
  {c : EvalResult.Completion} {callee : Nat} {p : EvalOtherRealm.Program}

open EvalOtherRealm (lex parse check)

def load : Code Realms Nat :=
  (atRealm .home (readValue top root "otherEval")).bind fun
  | .object i => .done i
  | _ => .blocked "not an eval reference"

theorem loaded : Trace load initial otherEvalRef initial := by
  have get : Trace (atRealm .home (readValue top root "otherEval")) initial
      (.object otherEvalRef) initial :=
    at_iff.mpr ⟨readValue_iff.mpr ⟨EvalOtherRealm.imported.2.1,rfl⟩,rfl⟩
  exact bind_iff.mpr ⟨_,_,get,done_iff.mpr ⟨rfl,rfl⟩⟩

def run (caller : Bool) (p : EvalOtherRealm.Program) : Code Realms Unit :=
  setup.bind fun _ =>
    (guardPlan (EvalVisibility.inner p.source = some (programBody p.name p.literal))).bind fun _ =>
      (missing .other p.name).bind fun _ =>
        load.bind fun id =>
          (dispatch id p.source caller).bind fun answer =>
            (guardPlan (answer = .normal .undef)).bind fun _ => inspect p

theorem run_iff : Trace (run caller p) ⟨fresh,fresh⟩ () z ↔
    z.home = entry ∧ ∃ t v, EvalOtherRealm.Trace p t z.other v := by
  constructor
  · intro ran
    obtain ⟨_,setupRun,rest⟩ := then_iff.mp ran
    cases (unique setupRun prepared).2
    obtain ⟨_,syntaxOK,rest⟩ := then_iff.mp rest
    obtain ⟨read,rfl⟩ := guard_iff.mp syntaxOK
    obtain ⟨_,missingRun,rest⟩ := then_iff.mp rest
    obtain ⟨vacant,rfl⟩ := missing_iff.mp missingRun
    obtain ⟨_,_,lookup,rest⟩ := bind_iff.mp rest
    obtain ⟨rfl,rfl⟩ := unique loaded lookup
    obtain ⟨_,m,called,rest⟩ := bind_iff.mp rest
    obtain ⟨_,fixed,t,v,inst⟩ := (enter_iff read).mp called
    obtain ⟨_,value,check⟩ := then_iff.mp rest
    obtain ⟨_,rfl⟩ := guard_iff.mp value
    obtain ⟨unresolved,first,data,last,rfl⟩ := inspect_iff.mp check
    rw [fixed] at unresolved
    exact ⟨fixed,t,v,read,vacant,inst,unresolved,first,data,last⟩
  · rintro ⟨fixed,t,v,step⟩
    have called : Trace (dispatch otherEvalRef p.source caller) initial (.normal .undef) z :=
      (enter_iff step.source).mpr ⟨rfl,fixed,t,v,step.instantiated⟩
    apply then_iff.mpr
    refine ⟨_,prepared,then_iff.mpr ⟨_,guard_iff.mpr ⟨step.source,rfl⟩,
      then_iff.mpr ⟨_,missing_iff.mpr ⟨step.vacant,rfl⟩,bind_iff.mpr ⟨_,_,loaded,
        bind_iff.mpr ⟨_,_,called,then_iff.mpr ⟨_,guard_iff.mpr ⟨rfl,rfl⟩,
          inspect_iff.mpr ⟨?_,step.first,step.data,step.last,rfl⟩⟩⟩⟩⟩⟩⟩
    rw [fixed]; exact step.unresolved

def Effects (caller : Bool) (p : EvalOtherRealm.Program) :=
  ∃ z, Trace (run caller p) ⟨fresh,fresh⟩ () z

theorem effects_iff : Effects caller p ↔ EvalOtherRealm.Effects caller p := by
  constructor
  · rintro ⟨z,ran⟩
    obtain ⟨_,t,v,step⟩ := run_iff.mp ran
    exact ⟨EvalOtherRealm.launch,t,z.other,v,step,step.effects caller⟩
  · rintro ⟨_,t,u,v,step,_⟩
    exact ⟨⟨entry,u⟩,run_iff.mpr ⟨rfl,t,v,step⟩⟩

theorem check_iff (caller p) : check p = true ↔ Effects caller p :=
  (EvalOtherRealm.check_iff caller p).trans effects_iff.symm

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects caller p

theorem pass_iff {src} : Pass caller src ↔ EvalOtherRealm.Pass caller src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => effects_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff strict p).mp ok⟩

theorem replay {src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true :=
  EvalOtherRealm.replay (pass_iff.mp ok)

theorem Pass.effects {src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ EvalOtherRealm.Read.script ts = some (p,[]) ∧
      ∀ mode, Effects mode p := by
  obtain ⟨ts,p,lexed,parsed,verified⟩ := replay ok
  exact ⟨ts,p,lexed,EvalOtherRealm.parse_iff.mp parsed,fun mode => (check_iff mode p).mp verified⟩

end JsProof.Test262.EvalOtherRealmComposition
