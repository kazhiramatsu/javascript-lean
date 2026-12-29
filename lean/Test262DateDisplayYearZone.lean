import Test262DateDisplayYear

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateDisplayYearZone

open Objects.Dates.Display
open DateDisplayYear (Policy Names Completed)

abbrev Program := DateDisplayYear.Program
abbrev lexAll := DateDisplayYear.lexAll
abbrev parse := DateDisplayYear.readAs true
abbrev check := DateDisplayYear.checkAs true

/-- Spaces, parentheses, line breaks and unpaired surrogates in the
implementation's name cannot change the fourth element. -/
theorem arbitrary {f : Fields} (ok : plain f = true) (units : List UInt16) :
    Objects.Strings.FieldPrefix.Fourth
      (spell f (some (units.map UInt16.toNat)) .full) f.year :=
  fourth_year ok (m := .full) rfl _

def Verified (p : Program) : Prop :=
  Completed (fun _ => none) p ∧ ∀ names : Names, Policy true names → Completed names p

theorem verified {p} (ok : check p = true) : Verified p :=
  ⟨DateDisplayYear.complete .omitted ok,fun _ policy => DateDisplayYear.complete policy ok⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.DateDisplayYearZone
