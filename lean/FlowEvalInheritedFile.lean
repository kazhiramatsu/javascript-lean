import FlowEvalInheritedSequence

/-!
The two mode-specific sources remain distinct. Admitting a source
in the wrong mode would require a trace of a blocked plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.EvalInheritedComposition
open Flow.Linear
open GeneratorMeta (V key num)
open Values (Text)
open EvalResult (Site)
open AnnexEval (State)
open EvalStrictness (Increment Before countWorld readBody inherited)
open EvalStrictnessComposition (invoke invoke_iff required observe observe_iff setupCount setupCount_eq)
open EvalInherited (directStrict directSloppy Rejection initial fault firstError secondError lastError)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
variable {s t u : State} {site : Site} {v : V} {text : Text} {why : Rejection}
  {strict : Bool} {p : EvalInherited.Program}

open EvalInherited (lex parse succeeds)

def start (strict : Bool) := if strict then initial else EvalStrictness.start

def run : Bool → EvalInherited.Program → Code State Unit
  | true,.errors x y z => errors x y z
  | false,.counts x y z => count x y z
  | _,_ => .blocked "unsupported inherited mode"

def Checked (strict : Bool) (p : EvalInherited.Program) :=
  ∃ t, Trace (run strict p) (start strict) () t

theorem checked_iff : Checked strict p ↔ EvalInherited.Checked strict p := by
  cases p with
  | errors x y z =>
    cases strict
    · exact ⟨fun ⟨_,hit⟩ => (by cases Flow.VM.execution_iff.mp hit),False.elim⟩
    · exact ⟨fun ⟨_,hit⟩ => (errors_iff.mp hit).1,fun ok => ⟨_,errors_iff.mpr ⟨ok,rfl⟩⟩⟩
  | counts x y z =>
    cases strict
    · constructor
      · rintro ⟨_,hit⟩
        obtain ⟨one,two,three,_⟩ := exact_count hit
        exact ⟨one,two,three,EvalInherited.countEffects one two three⟩
      · rintro ⟨one,two,three,_⟩
        obtain ⟨_,run,_⟩ := counted one two three
        exact ⟨_,run⟩
    · exact ⟨fun ⟨_,hit⟩ => (by cases Flow.VM.execution_iff.mp hit),False.elim⟩

theorem succeeds_iff (strict p) : succeeds strict p = true ↔ Checked strict p :=
  (EvalInherited.succeeds_iff strict p).trans checked_iff.symm

def Pass (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Checked strict p

theorem pass_iff {src} : Pass strict src ↔ EvalInherited.Pass strict src :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => checked_iff

theorem pass {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : succeeds strict p = true) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(succeeds_iff strict p).mp ok⟩

theorem replay {src} (ok : Pass strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ succeeds strict p = true :=
  EvalInherited.replay (pass_iff.mp ok)

end JsProof.Test262.EvalInheritedComposition
