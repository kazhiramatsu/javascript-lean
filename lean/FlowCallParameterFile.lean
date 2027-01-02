import FlowCallParameterYield

/-!
Both variants use the existing parser and preserve the restriction to
non-strict scripts. One branch observes both probes after the real rest
iteration. The other requests the generator before observing the value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallParameterComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Cell Region parameters variables globals)
open ParameterScopeComposition (dispatch dispatch_eq read read_eq put put_eq assign assign_eq
  resolve resolve_eq invoke invoke_eq deliver deliver_eq save save_eq mapped on_store)
open Values (Datum Text)
open CallParameter (Form Activation Output firstName lastName route initializer seed slot interval)
open CallParameter.Rest (remainder first finalState)
variable {s t : Store} {x y : Activation} {v w : Datum} {form : Form}
  {early request : Bool}
variable {i j : Iter} {out : Output} {outer inner : Datum}
open CallParameter.Identifier (root valid)
variable {declared : Bool}

open CallParameter (check lex parse)
variable {p : CallParameter.Program}

def Observed : CallParameter.Program → Prop
  | .rest f early outer text firstProbe lastProbe =>
    ∃ out j, Trace (drive f early outer text) {} out j ∧
      out.param = .text firstProbe ∧ out.last = .text lastProbe
  | .identifier declared n expected =>
    ∃ t, Trace (next declared true) (root (.number (.ofNat n))) (.number (.ofNat expected)) t

theorem observed_iff : Observed p ↔ CallParameter.Observed p := by
  cases p with
  | identifier => exact next_iff
  | rest f early outer text firstProbe lastProbe =>
    constructor
    · rintro ⟨out,j,ran,rest⟩;exact ⟨out,(drive_iff.mp ran).1,rest⟩
    · rintro ⟨out,ran,rest⟩;exact ⟨out,_,drive_iff.mpr ⟨ran,rfl⟩,rest⟩

theorem check_iff : check p = true ↔ Observed p :=
  CallParameter.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ CallParameter.Pass strict src := by
  constructor
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mp run⟩
  · rintro ⟨m,ts,p,input,parsed,run⟩; exact ⟨m,ts,p,input,parsed,observed_iff.mpr run⟩

theorem pass_sloppy {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) : Pass false (script false raw) :=
  ⟨rfl,ts,p,lexedWith lex bind comment tokens false,parsed,check_iff.mp ok⟩

theorem replay {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check p = true :=
  CallParameter.replay (pass_iff.mp ok)

theorem no_strict (src) : ¬ Pass true src := fun h => nomatch h.1

theorem Pass.result {strict src} (ok : Pass strict src) :
    strict = false ∧ ∃ ts p, LexedWith lex strict src ts ∧ CallParameter.grammar ts = some (p,[]) ∧
      Observed p := by
  obtain ⟨mode,ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨mode,ts,p,tokens,CallParameter.parse_iff.mp parsed,ok⟩

end JsProof.Test262.CallParameterComposition
