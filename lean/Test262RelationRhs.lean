import Test262RelationRhsAction

/-!
The admitted operands determine disjoint expected errors. The constructor catches the error and terminates normally.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationRhs
def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ Effects p

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {caller src} (ok : Pass caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩



theorem expected_shift {n f} (success : Effects ⟨.shiftObject n,f⟩) : f = .type := by
  obtain ⟨_,owner,h,_,_,hit,_⟩ := success
  change evaluate h owner (.shiftObject n) = some (.abrupt f) at hit
  rw [shift_throws] at hit
  cases hit
  rfl

theorem expected_missing {name f} (success : Effects ⟨.missing name,f⟩) :
    unbound name = true ∧ f = .reference := by
  obtain ⟨_,owner,h,_,_,hit,_⟩ := success
  change evaluate h owner (.missing name) = some (.abrupt f) at hit
  cases known : unbound name with
  | true =>
    rw [unresolved h owner known] at hit
    cases hit; exact ⟨rfl,rfl⟩
  | false => rw [evaluate,operand,known] at hit; cases hit

end JsProof.Test262.RelationRhs
