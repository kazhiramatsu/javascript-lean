import Test262FunctionNewParse

/-!
A Script linked to constructor operations and descriptor mutations in both ordinary and strict mode. The output measurement includes the actual comparison values and all helper descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionNew
open JsProof.Test262.Runtime (Tokens)

def Pass (m : Mode) (strict : Bool) (src : String) :=
  ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧ Observed p

theorem pass_both {m : Mode} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (strict : Bool) : Pass m strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,check_iff.mp ok⟩

theorem replay {m strict src} (ok : Pass m strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧ check p = true := by
  obtain ⟨ts,p,toks,parsed,result⟩ := ok
  exact ⟨ts,p,toks,parsed,check_iff.mpr result⟩

theorem Pass.result {m strict src} (ok : Pass m strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ Read.grammar m ts = some (p,[]) ∧ p.mode = m ∧
      ∀ call hooks, p.steps call hooks ∧ Run.execute call hooks p = some p.required := by
  obtain ⟨ts,p,toks,parsed,result⟩ := ok
  obtain ⟨source,mode⟩ := exact_source.mp parsed
  exact ⟨ts,p,toks,source,mode,fun a b =>
    ⟨result.1 a b,(Run.equivalent a b).mp (check_iff.mpr result)⟩⟩

end JsProof.Test262.FunctionNew
