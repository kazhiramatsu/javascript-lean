import Test262OrdinaryDynamicParse

/-!
Full Script and nested source witnesses with required strictness. The semantic observation includes the final global descriptors and caught construction errors, or the scope and identity of the eval result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OrdinaryDynamic
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure lit)
open GeneratorMeta (ascii unpack repack)
open AnnexConflict (textArgument Decoded)
open FunctionAccess (Mode)
open ForInGuard (ne)
open Values (Text)

def Pass (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read m ts = some p ∧ Observed strict p

theorem pass {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass m strict (script strict raw) := by
  obtain ⟨_,_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff mode).mp ok⟩

theorem pass_both {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {m strict src} (ok : Pass m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read m ts = some p ∧
      check p = true := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨_,_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,tokens,parsed,(check_iff mode).mpr result⟩

theorem Pass.trace {m strict src} (ok : Pass m strict src) :
    ∃ ts l p, LexedWith lex strict src ts ∧ grammar ts = some (l,[]) ∧ Recovered l p ∧
      p.mode = m ∧ run strict p = some (required strict p) ∧
      ∀ b, m.includes b = true → Observed b p := by
  obtain ⟨mode,ts,p,tokens,parsed,check⟩ := replay ok
  obtain ⟨l,outer,inner,rfl⟩ := read_iff.mp parsed
  exact ⟨ts,l,p,tokens,outer,recovered inner,rfl,(check_iff mode).mp check,(all_modes p).mp check⟩

end JsProof.Test262.OrdinaryDynamic
