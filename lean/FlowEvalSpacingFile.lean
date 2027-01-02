import FlowEvalSpacingSeries

/-!
The parser bounds the number of comparisons and checks every inner
token. The full program has the same postcondition with any dispatch
of accessor calls, including the one blocked on every invocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalSpacingComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Values (Text)
open GeneratorMeta (V num key)
open ClassicForDeep (Cell)
open ClassicForEmpty (evalVar)
open EvalSpacing (Term Site infinity engine written)
open AccessorCatalogue (realm callable)
variable {call : Objects.Calls Unit} {s t u : Cell} {strict : Bool} {text : Text}
  {c : EvalResult.Completion} {q : Site} {qs rs : List Site}

open EvalSpacing (lex parse check succeeds)

def run (call : Objects.Calls Unit) (strict : Bool) (qs : List Site) : Code Cell Unit :=
  require ((!qs.isEmpty) = true) (series call strict qs)

theorem run_iff : Trace (run call strict qs) .missing () t ↔ EvalSpacing.Runs strict qs t := by
  rw [run,Trace,Flow.VM.execution_iff,require_iff,EvalSpacing.Runs]
  exact and_congr_right fun _ => Flow.VM.execution_iff.symm.trans series_iff

def Runs (strict : Bool) (qs : List Site) (t : Cell) :=
  ∀ call, Trace (run call strict qs) .missing () t

theorem runs_iff : Runs strict qs t ↔ EvalSpacing.Runs strict qs t :=
  ⟨fun ok => run_iff.mp (ok GeneratorMeta.poisonCall),fun ok _ => run_iff.mpr ok⟩

def Effects (p : EvalSpacing.Program) := ∀ strict, ∃ last, Runs strict p last

theorem succeeds_iff : succeeds strict qs = true ↔ ∃ last, Runs strict qs last :=
  EvalSpacing.succeeds_iff.trans (exists_congr fun _ => runs_iff.symm)

theorem check_iff (p) : check p = true ↔ Effects p :=
  (EvalSpacing.check_iff p).trans (forall_congr' fun _ => exists_congr fun _ => runs_iff.symm)

def Pass (strict : Bool) (src : String) :=
  ∃ ts p last, LexedWith lex strict src ts ∧ parse ts = some p ∧ Runs strict p last

theorem pass_iff {src} : Pass strict src ↔ EvalSpacing.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => runs_iff

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) := by
  obtain ⟨last,run⟩ := (check_iff p).mp ok strict
  exact ⟨ts,p,last,lexedWith lex bind comment tokens strict,parsed,run⟩

theorem replay {src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true :=
  EvalSpacing.replay (pass_iff.mp ok)

theorem returned {src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ EvalSpacing.Read.Sites ts p ∧
      (!p.isEmpty) = true ∧ p.length ≤ 32 ∧
      Runs strict p
        (if strict then .missing else if p.any Site.declares then .own true (.num 0) else .missing) := by
  obtain ⟨ts,p,lexed,consumed,admitted,bounded,steps⟩ := EvalSpacing.returned (pass_iff.mp ok)
  exact ⟨ts,p,lexed,consumed,admitted,bounded,runs_iff.mpr ⟨admitted,steps⟩⟩

end JsProof.Test262.EvalSpacingComposition
