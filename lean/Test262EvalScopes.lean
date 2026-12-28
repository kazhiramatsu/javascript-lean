import Test262EvalScopesCheck

/-!
Source proof for both lookup and receiver observations, with caller strictness and the direct versus indirect route retained in the recovered execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalScopes
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)
open FunctionAccess (Mode)
open Objects.Compound
open EvalResult (Site Engine)
open GeneratorMeta (hidden flag)
def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m strict src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,tokens,parsed,(check_iff p).mpr result⟩

theorem Pass.effects {m strict src} (ok : Pass m strict src) :
    ∃ ts test t, LexedWith lex strict src ts ∧ Read.grammar ts = some (test,[]) ∧
      Read.required test = m ∧ execute strict test = some t ∧ Effects strict test t := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨outer,admitted,_⟩ := read_iff.mp parsed
  obtain ⟨t,history⟩ := result _ mode
  exact ⟨ts,p.test,t,tokens,outer,admitted,execute_iff.mpr history,history⟩

end JsProof.Test262.EvalScopes
