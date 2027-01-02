import FlowEvalForeignResult

/-!
Only a non-strict source may bind the name eval in this fragment.
The exact outcome retains both realms, each x and its independent
configurability bit. No caller-local record escapes the final return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalForeignComposition
open Flow.Linear
open GeneratorMeta (V key ascii num)
open Values (Text)
open EvalCells (Store top root inside localFrame localId)
open EvalCellsComposition (readValue readValue_iff readValue_eq reserve declare declare_eq)
open EvalOtherRealm (Realm Realms evalId otherRef otherEvalRef reference fresh)
open EvalOtherRealmComposition (atRealm at_eq at_iff indirect routed allocate)
open EvalForeign (text allocated before after home away finalState)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique lift_store)
variable {s t u : Store} {w z : Realms} {v : V} {caller : Bool} {code outer remote : Text}
  {p : EvalForeign.Program}

open EvalForeign (lex parse check)

def run (p : EvalForeign.Program) : Code Realms Unit :=
  (launch p.outer).bind fun _ =>
    (dispatch false p.code).bind fun _ => atRealm .home (finish p.expected)

theorem run_iff :
    Trace (run p) ⟨fresh,fresh⟩ () z ↔
      ∃ remote, EvalForeign.inner p.code = some remote ∧ p.outer = p.expected ∧
        z = ⟨finalState p.outer,away remote⟩ := by
  constructor
  · intro ran
    obtain ⟨_,entry,rest⟩ := then_iff.mp ran
    cases (unique entry (launched _)).2
    obtain ⟨_,call,value⟩ := then_iff.mp rest
    obtain ⟨r,read,rfl⟩ := selected_iff.mp call
    obtain ⟨pass,eq⟩ := at_iff.mp value
    obtain ⟨same,post⟩ := finish_iff.mp pass
    rw [post] at eq
    exact ⟨r,read,same,eq.symm⟩
  · rintro ⟨r,read,same,rfl⟩
    exact then_iff.mpr ⟨_,launched _,then_iff.mpr ⟨_,selected read ..,
      at_iff.mpr ⟨finish_iff.mpr ⟨same,rfl⟩,rfl⟩⟩⟩

def Effects (p : EvalForeign.Program) := ∃ z, Trace (run p) ⟨fresh,fresh⟩ () z

theorem effects_iff : Effects p ↔ EvalForeign.Effects p := by
  constructor
  · rintro ⟨z,run⟩
    obtain ⟨r,read,same,_⟩ := run_iff.mp run
    obtain ⟨bound,called⟩ := EvalForeign.selected read p.outer false
    exact ⟨r,read,EvalForeign.fullBody read,bound,called,by rw [← same];exact EvalForeign.observe _ _⟩
  · rintro ⟨r,read,_,_,_,observed⟩
    exact ⟨_,run_iff.mpr ⟨r,read,observed.eq,rfl⟩⟩

theorem check_iff (p) : check p = true ↔ Effects p :=
  (EvalForeign.check_iff p).trans effects_iff.symm

def Pass (strict : Bool) (src : String) :=
  strict = false ∧ ∃ ts p, LexedWith lex false src ts ∧ parse ts = some p ∧ Effects p

theorem pass_iff {strict src} : Pass strict src ↔ EvalForeign.Pass strict src :=
  and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => effects_iff

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,(check_iff p).mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  EvalForeign.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

end JsProof.Test262.EvalForeignComposition
