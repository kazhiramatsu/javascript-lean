import FlowIfChoiceStatement
import Test262IfChoice

/-!
Ordinary Script in both modes. Parsing, the required nonempty branch
count, and absence of any constructed harness failure are retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IfChoiceComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff done_iff)
open IfChoice (Store Scope V Wrapper Body Leaf Stmt)
open GeneratorMeta (truth flag num key)
variable {s t : Store} {scope : Scope} {e : IfChoice.Expr} {p : Stmt} {r : TryFlow.Result V}

open IfChoice (lex parse check)

def Observed (p : Stmt) : Prop :=
  ∃ t, Trace (build p none) {} (.normal (some .undef)) t ∧ 0 < t.tested ∧ t.failed = 0

theorem observed_iff : Observed p ↔ IfChoice.Observed p := by
  constructor
  · rintro ⟨t,run,tested,clean⟩
    exact ⟨_,t,IfChoice.implements p,build_iff.mp run,tested,clean,IfChoice.safe p⟩
  · rintro ⟨f,t,impl,run,tested,clean,_⟩
    rw [← impl.unique] at run
    exact ⟨t,build_iff.mpr run,tested,clean⟩

theorem check_iff : check p = true ↔ Observed p := IfChoice.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ IfChoice.Pass strict src := by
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
  IfChoice.replay (pass_iff.mp ok)

end JsProof.Test262.IfChoiceComposition
