import FlowTryCatchOptional
import Test262TryCatch

/-!
One parsed tree is checked in both strictness modes, including
temporary bindings, an optional catch parameter, and replacement
throws. A passing reference check must observe the correct prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryCatchComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V context scopes)
open TryFlowComposition (Implements)
variable {s t : World} {strict : Bool} {name : String} {v : V} {out : TryFlow.Result V}

open TryCatch (lex parse check realm)
variable {p : TryCatch.Program}

def Passed (strict : Bool) : TryCatch.Program → Prop
  | .declaration d => Declared strict d
  | .scope x y => Examined strict x y
  | .lexical b => Optional strict b
  | .replace => Trace tester (realm [] [] {}) (.error (.object 4)) (realm [] [] {})

theorem passed_iff : Passed strict p ↔ TryCatch.Passed strict p := by
  cases p with
  | declaration => exact declaration_iff
  | scope => exact examined_iff
  | lexical => exact optional_iff
  | replace => exact replacement_iff

def Observed (p : TryCatch.Program) := ∀ strict, Passed strict p

theorem observed_iff : Observed p ↔ TryCatch.Observed p :=
  ⟨fun run mode => passed_iff.mp (run mode),fun run mode => passed_iff.mpr (run mode)⟩

theorem check_iff : check p = true ↔ Observed p :=
  TryCatch.check_iff.trans observed_iff.symm

def Pass (strict : Bool) (src : String) : Prop :=
  ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ Observed p

theorem pass_iff {strict src} : Pass strict src ↔ TryCatch.Pass strict src := by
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
  TryCatch.replay (pass_iff.mp ok)

end JsProof.Test262.TryCatchComposition
