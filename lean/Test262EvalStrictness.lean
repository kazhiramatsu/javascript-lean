import Test262EvalStrictnessParse

/-!
Source-level proof with the exact required Script modes. The same observation checks the full global sequence, block lookup or strict assignment, and certifies an actual exception where the harness requests one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalStrictness
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open AnnexEval (State)
open EvalResult (Site Engine)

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
    ∃ ts test, LexedWith lex strict src ts ∧ Read.script ts = some (test,[]) ∧
      Read.admitted m test = true ∧ Observed strict test := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨outer,admitted,_⟩ := read_iff.mp parsed
  exact ⟨ts,p.test,tokens,outer,admitted,result _ mode⟩

end JsProof.Test262.EvalStrictness
