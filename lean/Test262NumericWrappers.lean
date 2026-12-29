import Test262NumericWrappersRead

/-!
Closed-source verification for both Script variants. The conclusion
exhibits the first call's operand preparation, numeric transition and
state passed through the remaining statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericWrappers
open JsProof.Values JsProof.Objects
open NumericPrefix (V Op Policy Expected)
open BoxedBrand (Family World)

def Pass (strict : Bool) (source : String) :=
  ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧ Effects a

theorem verified {raw header body : String} {ts a}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some a)
    (ok : approved a = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,a,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts a, LexedWith lex strict source ts ∧ parse ts = some a ∧ approved a = true := by
  obtain ⟨ts,a,lexed,read,effects⟩ := ok
  exact ⟨ts,a,lexed,read,approved_iff.mpr effects⟩

theorem Pass.first (ok : Pass strict source) :
    ∃ ts a q qs v t x y s u, LexedWith lex strict source ts ∧ parse ts = some a ∧
      a.rows = q::qs ∧ Called q.input BoxedBrand.initial v t ∧ transform q.form v = some x ∧
      Observed t q.right y s ∧ compare q.branch x y = true ∧ Sequence s qs u := by
  obtain ⟨ts,a,lexed,read,nonempty,t,run⟩ := ok
  cases eq : a.rows with
  | nil => exact (nonempty eq).elim
  | cons q qs =>
    rw [eq] at run
    cases run with
    | next row more =>
      obtain ⟨v,s,x,y,called,shape,other,yes⟩ := row
      exact ⟨ts,a,q,qs,v,s,x,y,_,_,lexed,read,eq,called,shape,other,yes,more⟩

end JsProof.Test262.NumericWrappers
