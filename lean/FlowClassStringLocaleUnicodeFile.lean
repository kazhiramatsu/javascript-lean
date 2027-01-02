import FlowClassStringLocaleChain

/-! Preserve the original token boundaries, mandatory line feeds and body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringLocaleUnicode.LocaleFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (methods models)
open StringLocale (site initial)
open StringMethodLoan.LoanFlow (resolve resolve_iff)
open Flow.UnicodeSchedule (applyCase case_effect)
open Strings.LocaleCase (Domain)
variable {permit : Domain}

def Complete (body : String) := ∃ p, Reads body p ∧ p ≠ [] ∧ Script p

theorem join {left right} (a : Complete left) (b : Complete right) :
    Complete (left ++ ("\n" ++ right)) := by
  obtain ⟨p,first,nonempty,head⟩ := a
  obtain ⟨q,second,_,tail⟩ := b
  refine ⟨p ++ q,.join first second,?_,append head tail⟩
  cases p with
  | nil => exact False.elim (nonempty rfl)
  | cons => intro no; cases no

theorem section_iff {body} : Complete body ↔ Section body :=
  ⟨fun ⟨p,read,n,run⟩ => ⟨p,read,n,script_iff.mp run⟩,
   fun ⟨p,read,n,rows⟩ => ⟨p,read,n,script_iff.mpr rows⟩⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ header body, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Complete body

theorem pass_iff {strict effective} : Pass strict effective ↔ StringLocaleUnicode.Pass strict effective :=
  ⟨fun ⟨a,b,s,h,c⟩ => ⟨a,b,s,h,section_iff.mp c⟩,
   fun ⟨a,b,s,h,c⟩ => ⟨a,b,s,h,section_iff.mpr c⟩⟩

end JsProof.Test262.StringLocaleUnicode.LocaleFlow
