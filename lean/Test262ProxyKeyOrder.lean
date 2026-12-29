import Test262ProxyKeyOrderRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.ProxyKeyOrder

theorem element_eq {x y : Objects.Key} : element x = element y ↔ x = y := by
  constructor
  · intro eq
    cases x <;> cases y <;> cases eq <;> rfl
  · exact congrArg element

theorem comparison {xs ys : List Objects.Key} :
    xs.map element = ys.map element ↔ xs = ys := by
  constructor
  · induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact fun _ => rfl
      | cons => exact fun h => nomatch h
    | cons x xs ih =>
      cases ys with
      | nil => exact fun h => nomatch h
      | cons y ys =>
        intro eq
        obtain ⟨head,tail⟩ := List.cons.inj eq
        exact congr (congrArg List.cons (element_eq.mp head)) (ih tail)
  · exact congrArg (List.map element)

theorem observed {p : Program} {t : World} (done : run p.script = some t) :
    check p = true ↔ (visible t).map element = p.expected.map element := by
  rw [check,done,comparison]
  exact decide_eq_true_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.ProxyKeyOrder
