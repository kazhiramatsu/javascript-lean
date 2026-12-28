import Test262FreshSealRead

/-! The assertion in these expression statements is normal completion.
Success requires an actual permitted constructor, at least one layout
and the SetIntegrityLevel proof for every allowed layout. No function
is compiled in the ordinary profile. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.FreshSeal

def Pass (dynamicProfile strict : Bool) (effective : String) : Prop :=
  ∃ ts c, LexedWith lexAll strict effective ts ∧ parse ts = some c ∧ Verified dynamicProfile c

theorem pass {src header body : String} {ts : Runtime.Tokens} {c : Invocation}
    {dynamicProfile : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexAll body = .ok ts) (parsed : parse ts = some c)
    (accepted : check dynamicProfile c = true) (strict : Bool) :
    Pass dynamicProfile strict (script strict src) :=
  ⟨ts,c,lexedWith lexAll bind comment tokenized strict,parsed,check_iff.mp accepted⟩

theorem no_dynamic_code {c : Invocation} (ok : Verified false c) :
    ∀ sample, c ≠ .compiled sample := by
  intro sample same
  cases same
  exact Bool.noConfusion ok.1

theorem disjoint (c : Invocation) (ordinary : check false c = true) : check true c = false := by
  have absent := (check_iff.mp ordinary).1
  rw [check,absent];rfl

end JsProof.Test262.FreshSeal
