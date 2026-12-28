import Test262EvalGlobalEffects
import Test262Reflexivity

/-!
Each accepted Script has one eval call and a complete trace of declaration instantiation, assignment, property verification when requested and final assertions. The helper flag is fixed by its harness profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalGlobal
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionAccess (Mode)
open GeneratorMeta (World poisonCall fn link hidden)
open EvalResult (Site Engine)
open FunctionNew.Read (Reader)
open EvalScopes (Call)
open AnnexEval (State Literal)
open AnnexOverwrite (globalId)
open AnnexProperty (view self allowed permit)
open Objects.Properties (Fields Applied)
open AsyncFromSync (booleanToken endObject)

def Pass (helper : Bool) (m : Mode) (strict : Bool) (src : String) :=
  m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧
    read helper m ts = some p ∧ ∀ caller, m.includes caller = true → Observed caller p.test

theorem pass {helper} {m : Mode} {strict : Bool} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read helper m ts = some p)
    (ok : check p = true) (mode : m.includes strict = true) : Pass helper m strict (script strict raw) := by
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem pass_both {helper} {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : read helper .both ts = some p)
    (ok : check p = true) (strict : Bool) : Pass helper .both strict (script strict raw) :=
  pass bind comment tokens parsed ok rfl

theorem replay {helper m strict src} (ok : Pass helper m strict src) :
    m.includes strict = true ∧ ∃ ts p, LexedWith lex strict src ts ∧ read helper m ts = some p ∧
      check p = true := by
  obtain ⟨mode,ts,p,tokens,parsed,result⟩ := ok
  obtain ⟨_,_,rfl⟩ := read_iff.mp parsed
  exact ⟨mode,ts,p,tokens,parsed,(check_iff p).mpr result⟩


theorem Pass.effects {helper m caller src} (ok : Pass helper m caller src) :
    ∃ ts p s t u w z v, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧
      Read.admitted helper m p = true ∧ Recovered p.call.text p.code ∧
      Witness caller p s t u w z v ∧
      EvalResult.Performs engine true ⟨caller,p.call.direct⟩
        (.primitive (.text p.call.text)) s (.normal v) w := by
  obtain ⟨mode,ts,p,lexed,parsed,verified⟩ := ok
  obtain ⟨z,s,t,u,w,v,run⟩ := verified caller mode
  obtain ⟨source,allowed,_⟩ := read_iff.mp parsed
  exact ⟨ts,p.test,s,t,u,w,z,v,lexed,source,allowed,recovered (argument parsed),run,
    run.delivered (argument parsed)⟩

end JsProof.Test262.EvalGlobal
