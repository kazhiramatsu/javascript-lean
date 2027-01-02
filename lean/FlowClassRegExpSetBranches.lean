import FlowClassRegExpNamedExec
import ObjectRegExpPropertyExec
import ObjectRegExpNamedRun

/-! Restore both hit boundaries and captures after walking either the
    original code units or decoded code points. The walk retries on failure. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PatternActions
open Objects
open Values (Text Number)
open ObjectEffect (Code next chain)
open Effect (Implements)
open RegExpCore (Hit Matcher AnswerId)
open RegExpUnit (Ops)
open RegExpNamedContext (alphabet restore)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

variable {W : Type} {vm : System W Q R}

def alphabetSearch (u : Bool) (s : Text) (compile : Text → Matcher) :
    Plan W Q R (Option Hit) :=
  .read fun _ =>
    let input := alphabet u s
    (scan (compile input) false 0 input).bind fun h => .done (restore u s h)

theorem alphabetSearch_iff (u s compile) :
    Implements vm (alphabetSearch u s compile)
      (fun w => some (restore u s (RegExpContext.walk (compile (alphabet u s)) false 0 (alphabet u s)),w)) := by
  intro w r t
  rw [alphabetSearch,Runs.read_iff,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,steps,done⟩
    cases (scan_iff ..).mp steps
    cases done
    rfl
  intro same
  cases same
  exact ⟨_,_,(scan_iff ..).mpr rfl,.done⟩

def propertySearch (p : RegExpProperty.Rule) (s : Text) : Plan W Q R (Option Hit) :=
  alphabetSearch p.unicode s fun _ => RegExpCore.character p.permit

def contextSearch (p : RegExpNamedContext.Program) (s : Text) : Plan W Q R (Option Hit) :=
  alphabetSearch p.unicode s fun input => RegExpContext.compile input {} p.body

theorem propertySearch_iff (p s n) :
    Implements vm (propertySearch p s) (fun w => some (p.search s n,w)) :=
  alphabetSearch_iff ..

theorem contextSearch_iff (p s) :
    Implements vm (contextSearch p s) (fun w => some (p.find s,w)) :=
  alphabetSearch_iff ..

end JsProof.Flow.PatternActions
