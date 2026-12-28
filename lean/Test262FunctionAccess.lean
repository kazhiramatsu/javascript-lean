import Test262FunctionAccessRead

/-!
Projection of ordinary and bound function properties for authenticated Scripts. All observed calls and assignments use the original function receiver, while fresh constructed objects use their own ordinary prototype route.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open JsProof.Test262.Runtime (Tokens)

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ Observed strict p

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) :=
  ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff (linked parsed).allowed mode).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m strict src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := by
  obtain ⟨mode,ts,p,toks,parsed,result⟩ := ok
  exact ⟨mode,ts,p,toks,parsed,(check_iff (linked parsed).allowed mode).mpr result⟩

theorem Pass.trace {m strict src} (ok : Pass m strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Linked m ts p ∧
      (p.needsStrict = true → strict = true) ∧
      ∀ layout, execute layout p = some (outcome layout p) := by
  obtain ⟨_,ts,p,toks,parsed,result⟩ := ok
  exact ⟨ts,p,toks,linked parsed,result⟩

end JsProof.Test262.FunctionAccess
