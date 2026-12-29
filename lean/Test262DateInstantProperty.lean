import Test262Properties

/-!
Temporal Stage 4, 21 December 2026, §14.9.1. The method has zero
required arguments. ECMA-262 §18 supplies the ordinary built-in
function and method attributes. No expectations come from the table.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DateInstantProperty

def method : Properties.Method :=
  ⟨["Date","prototype"],"toTemporalInstant","toTemporalInstant",0⟩

def methods : Properties.Table := [method]

abbrev lexAll := Values.Source.lexAll
abbrev Program := Properties.Statement

def parse (ts : Values.Source.Tokens) : Option Program := do
  let [s] ← Properties.parse ts | none
  return s

def check (s : Program) := s.check methods
def Verified (s : Program) := s.normal methods

theorem verified {s : Program} (ok : check s = true) : Verified s :=
  (s.check_iff methods).mp ok

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Values.Source.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.DateInstantProperty
